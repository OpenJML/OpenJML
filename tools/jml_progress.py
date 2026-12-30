#!/usr/bin/env python3
"""Table, by day, of the JDK library methods that have .jml declarations, specs and tests (#1099).

Usage: jml_progress.py [--since=YYYY-MM-DD] [--until=YYYY-MM-DD] [--branch=dev-21] [--jobs=6] [--no-totals]
  --since   first day of the table (default: 30 days ago); the row before it is the state before that day
  --until   last day of the table (default: today)
  --branch  the branch, of both OpenJML and Specs, that is measured
  --jobs    number of concurrent Java processes

Each row is the committed state of the branch at the end of a day (local time), so work counts on the day it was
merged. Days on which neither the library specs nor the client tests changed are omitted. A second table compares the
last row with the number of methods in the JDK.

Columns:
  Declared    public and protected Java methods and constructors declared in the java.* and javax.* .jml files, nested
              classes included. Model methods and members of non-public classes are not counted.
  With specs  those with a specification case of their own (JML modifiers alone, such as pure, do not count, nor do
              specs inherited from an overridden method)
  With tests  those called by a client test of their class: a Test*.java in OpenJMLTest/testspecs, in the folder
              <pkg-Class> or <pkg-Class>-<suffix>, in Java code or in JML, whether or not they have specs.
              Calls from other classes' tests, and other test suites, do not count.

Limits: a call counts as a test however little of the method's behavior is checked, and even if its proof is a known
failure. A call through a subclass's static type to a method it overrides counts for the subclass only. Old versions
of the tests are read by the current OpenJML with the specs of the last row; those with errors are listed on stderr,
since calls in them may be missed.

Uses the Specs repository beside OpenJML and the JDK built in this checkout (cf. jml_review.py).
"""

import argparse
import collections
import concurrent.futures
import datetime
import glob
import io
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile

TOOLS = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(TOOLS)
SPECS = os.path.realpath(os.path.join(ROOT, '..', 'Specs'))
SRC = os.path.join(ROOT, 'OpenJMLsrc')
PROGRESS = os.path.join(TOOLS, 'jml_progress', 'JmlProgress.java')
MEMBERS = os.path.join(TOOLS, 'jml_review', 'JmlMembers.java')
TESTSPECS = 'OpenJMLTest/testspecs'


def git(repo, *args):
    return subprocess.run(['git', '-C', repo] + list(args), stdout=subprocess.PIPE, check=True).stdout


def java_command():
    java = glob.glob(os.path.join(SRC, 'build', '*', 'jdk', 'bin', 'java'))
    if not java:
        sys.exit('no built OpenJML JDK under ' + SRC + '/build')
    exports = subprocess.run(['bash', '-c', '. "$INSTALL/setup-exports"; echo $OPENJML_EXPORTS'],
                             env=dict(os.environ, INSTALL=SRC), capture_output=True, text=True).stdout.split()
    return [java[0], '--patch-module=jdk.compiler=' + os.path.join(SRC, 'libs', 'jSMTLIB.jar')] + exports \
        + ['--add-exports', 'jdk.compiler/com.sun.tools.javac.file=ALL-UNNAMED']


def run_java(args, specs, stdin=''):
    env = dict(os.environ, OPENJML_SPECS=specs)
    env.pop('NOJML', None)
    r = subprocess.run(java_command() + args, env=env, input=stdin, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(os.path.basename(args[0]) + ' failed:\n' + r.stderr[-3000:])
    return r.stdout.splitlines()


def last_commits(repo, branch):
    """The last first-parent commit of the branch on each day, oldest first, as [(day, commit)]"""
    days = {}
    log = git(repo, 'log', '--first-parent', '--date=format-local:%Y-%m-%d', '--format=%cd %H', branch).decode()
    for line in log.splitlines():
        day, commit = line.split()
        days.setdefault(day, commit)
    return sorted(days.items())


def files_at(repo, commit, suffix, *paths):
    """The files with the suffix in a commit: path -> blob id"""
    out = {}
    for line in git(repo, 'ls-tree', '-r', commit, '--', *paths).decode().splitlines():
        info, path = line.split('\t')
        if path.endswith(suffix):
            out[path] = info.split()[2]
    return out


def snapshots(branch, since, until):
    """The rows as (label, Specs commit, .jml files, test files), beginning with the state before 'since'"""
    specs, tests = last_commits(SPECS, branch), last_commits(ROOT, branch)
    days = sorted({d for d, _ in specs + tests if since <= d <= until})
    out = []
    for day in [None] + days:
        def at(commits):
            before = [c for d, c in commits if (d < since if day is None else d <= day)]
            return before[-1] if before else sys.exit('no commits on ' + branch + ' before ' + since)
        commit = at(specs)
        jml = files_at(SPECS, commit, '.jml', 'specs/java', 'specs/javax')
        java = {p: b for p, b in files_at(ROOT, at(tests), '.java', TESTSPECS).items()
                if os.path.basename(p).startswith('Test')}
        if not out or (jml, java) != out[-1][2:]:
            out.append((day or 'Before ' + since, commit, jml, java))
    return out


def write_blobs(repo, blobs, folder):
    """Writes each blob (id -> path in the repository) to folder/<id>/<file name>; returns id -> file"""
    data = subprocess.run(['git', '-C', repo, 'cat-file', '--batch'], input='\n'.join(blobs).encode() + b'\n',
                          stdout=subprocess.PIPE, check=True).stdout
    out, pos = {}, 0
    for blob, path in blobs.items():
        # each blob is '<id> blob <size>', a newline, the content, and a newline
        start = data.index(b'\n', pos) + 1
        end = start + int(data[pos:start].split()[2])
        pos = end + 1
        os.makedirs(os.path.join(folder, blob))
        out[blob] = os.path.join(folder, blob, os.path.basename(path))
        with open(out[blob], 'wb') as f:
            f.write(data[start:end])
    return out


def tested_class(test, classes):
    """The class (of those with a .jml) that a client test is for, from its folder: <pkg-Class>[-<suffix>]"""
    name = os.path.basename(os.path.dirname(test)).replace('-', '.')
    while name and name not in classes:
        name = name.rpartition('.')[0]
    return name


def simple(erased):
    """JmlMembers' name(erased qualified types) with simple type names, as JmlProgress prints"""
    name, _, params = re.sub(r'\s*@[\w.]+\s*', '', erased).partition('(')  # without type annotations
    types = params.rstrip(')').replace('...', '[]').split(',')
    return name + '(' + ','.join(re.sub(r'.*[.$]', '', t.strip()) for t in types) + ')'


def class_of(jml):
    return jml[len('specs/'):-len('.jml')].replace('/', '.')


def declarations(snaps, tmp, pool, jobs):
    """.jml blob -> [(method, kind of spec)]"""
    files = write_blobs(SPECS, {b: p for s in snaps for p, b in s[2].items()}, os.path.join(tmp, 'jml'))
    names = sorted(files.values())
    parts = [p for p in (names[k::jobs] for k in range(jobs)) if p]
    out = collections.defaultdict(list)
    for lines in pool.map(lambda p: run_java([PROGRESS, '--declarations'], SPECS + '/specs', '\n'.join(p) + '\n'), parts):
        for line in lines:
            file, method, kind = line.split('\t')
            out[os.path.basename(os.path.dirname(file))].append((method, kind))
    return out


def test_calls(snaps, tmp, pool, jobs):
    """test blob -> the methods it calls. All versions are attributed with the specs of the last row: which version of
    the specs is used rarely affects what a call resolves to, and the current OpenJML rejects some old ones."""
    files = write_blobs(ROOT, {b: p for s in snaps for p, b in s[3].items()}, os.path.join(tmp, 'tests'))
    with tarfile.open(fileobj=io.BytesIO(git(SPECS, 'archive', snaps[-1][1], 'specs'))) as tar:
        tar.extractall(tmp)
    names = sorted(files.values())
    parts = [p for p in (names[k::jobs] for k in range(jobs)) if p]
    out, bad = {}, []
    for lines in pool.map(lambda p: run_java([MEMBERS, '--calls'] + p, tmp + '/specs'), parts):
        for line in lines:
            info = json.loads(line)
            blob = os.path.basename(os.path.dirname(info['file']))
            out[blob] = {o + '#' + simple(m) for o, _, m in (c.partition('#') for c in info['calls'])}
            if info['exit'] != 0:
                bad.append(os.path.basename(info['file']) + ' (' + blob[:10] + ')')
    if bad:
        # TestBoolean is always one: it names a model field that its .jml declares only for ESC
        print(f'{len(bad)} test file versions have errors with the current OpenJML: ' + ', '.join(sorted(bad)),
              file=sys.stderr)
    return out


def count(snap, declared, calls):
    """(declared, with specs, with tests) of one row"""
    _, _, jml, tests = snap
    classes = {class_of(p) for p in jml}
    called = collections.defaultdict(set)
    for path, blob in tests.items():
        called[tested_class(path, classes)] |= calls[blob]
    total = specified = tested = 0
    for path, blob in jml.items():
        cls = class_of(path)
        package = cls.rpartition('.')[0]
        for method, kind in declared[blob]:
            total += 1
            specified += kind == 'cases'
            tested += package + '.' + method in called[cls]
    return total, specified, tested


def print_table(header, rows):
    print('| ' + ' | '.join(header) + ' |')
    print('|---|' + '---:|' * (len(header) - 1))
    for r in rows:
        print('| ' + ' | '.join(str(x) for x in r) + ' |')


def main():
    today = datetime.date.today()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--since', default=str(today - datetime.timedelta(days=30)))
    ap.add_argument('--until', default=str(today))
    ap.add_argument('--branch', default='dev-21')
    ap.add_argument('--jobs', type=int, default=6)
    ap.add_argument('--no-totals', action='store_true')
    args = ap.parse_args()
    for day in (args.since, args.until):
        datetime.date.fromisoformat(day)

    snaps = snapshots(args.branch, args.since, args.until)
    with tempfile.TemporaryDirectory(prefix='jml_progress') as tmp, \
            concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        totals = None if args.no_totals else pool.submit(run_java, [PROGRESS, '--totals'], SPECS + '/specs')
        declared = declarations(snaps, tmp, pool, args.jobs)
        calls = test_calls(snaps, tmp, pool, args.jobs)
        totals = totals and dict(line.split('\t') for line in totals.result())

    rows, prev = [], None
    for snap in snaps:
        now = count(snap, declared, calls)
        row = [snap[0]]
        for k, n in enumerate(now):
            row += [n, '' if prev is None else f'{n - prev[k]:+d}' if n != prev[k] else 0]
            if k > 0:
                row.append(f'{100 * n / now[0]:.1f}')
        rows.append(row)
        prev = now
    print_table(['Day', 'Declared', 'Change', 'With specs', 'Change', '% of declared',
                 'With tests', 'Change', '% of declared'], rows)

    if totals:
        classes = {class_of(p) for p in snaps[-1][2]}
        packages = {c.rpartition('.')[0] for c in classes}
        scopes = [('All java.* and javax.*', lambda c: True),
                  ('Packages with a .jml', lambda c: c.rpartition('.')[0] in packages),
                  ('Classes with a .jml', lambda c: c in classes)]
        rows = []
        for name, included in scopes:
            sizes = [int(n) for c, n in totals.items() if included(c)]
            rows.append([name, len(sizes), sum(sizes)] + [f'{100 * n / sum(sizes):.1f}%' for n in prev])
        print()
        print_table(['JDK scope', 'Classes', 'Methods', 'Declared', 'With specs', 'With tests'], rows)


if __name__ == '__main__':
    main()
