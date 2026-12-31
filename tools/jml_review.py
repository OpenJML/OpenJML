#!/usr/bin/env python3
"""Review library specifications for completeness, class by class (#1099).

A deterministic version of the review a person (or Claude) does when asked whether the specs of a library class are
complete. It does not judge whether specs are correct; SpecsEsc, SpecsRac and SpecsVerify do that.
The checks are expected to evolve: add new ones at the end of the list below, with a new id.

Usage: jml_review.py [options] [<fully.qualified.Class>...]
  --all            review every JDK class (java.*, javax.*) that has a .jml in the Specs repository
  --inventory      also list the public classes of the reviewed modules' exported packages that have no .jml
                   (whole packages without any .jml as one line each)
  --problems       print only classes with findings that are not accepted
  --accepted       also print the accepted findings
Exit status: 1 if any ERROR finding is not accepted, else 0.

Paths are found from this script's location in an OpenJML checkout: the Specs repository is ../Specs/specs (beside
OpenJML), client tests and SpecsVerify entries (expected-verify, options-verify) are in
OpenJMLTest/testspecs/<group>/<pkg-Class>/, and the built OpenJML JDK is under OpenJMLsrc/build/.
Facts about the specs come from
tools/jml_review/JmlMembers.java, run on the built JDK, which loads each class with its .jml (as SpecsBase does)
and attributes each client test with --check (so calls inside JML checks count).

Deprecated classes are skipped (listed in the summary). Classes outside the JDK (org.*) are not reviewed.

Findings have a level:
  ERROR   a definite gap
  REVIEW  a judgment call: either fix it or accept it with a reason
  NOTE    a known gap already recorded elsewhere (a testspecs 'declared' file), shown for completeness
A finding is accepted by a line in OpenJMLTest/testspecs-review/<fully.qualified.Class>:
    <check id> <subject>    # reason
where <check id> and <subject> are as printed (the subject '*' accepts every finding of that check for the class).
An accepted finding is not printed (unless --accepted) and does not affect the exit status.

Checks (members are the class's public and protected, non-deprecated, non-synthetic members, nested classes
included; methods that override a supertype method inherit its specs):
  N1  ERROR   the .jml states nullable_by_default or non_null_by_default explicitly (never relying on the
              command-line default)
  D1  ERROR   every member of the JDK class is declared in the .jml (NOTE if listed in its testspecs 'declared' file)
  S1  ERROR   every declared method or constructor that overrides nothing has a specification case
              (REVIEW if it has only JML modifiers such as pure; NOTE if listed in 'declared')
  T1  ERROR   the class has a client test, testspecs/<group>/<pkg-Class>/Test*.java
  T2  ERROR   the client test calls every specified method and constructor declared in the .jml (in Java code
              or in JML, matched by declaring class and erased signature)
  T3  ERROR   every client-test method with a check (other than 'check false') is shown to be feasible at its returns
              (by the feasibility checks in 'expected') or has a wrong_ twin wrong_<name> or wrong_<name>_1, ...; some
              other method (normally main) calls each twin. A wrong_ method is meant for a statement that is neither
              provable nor always false; one that only negates a check adds nothing to the feasibility check.
  T4  REVIEW  under nullable_by_default, the client test passes null to some call (when the class has methods or
              constructors with reference parameters)
  V1  ERROR   the class (not an interface without default or static methods) has a SpecsVerify entry,
              testspecs/<group>/<pkg-Class>/expected-verify
  V2  REVIEW  each method excluded in the SpecsVerify options (other than serialization methods),
              listed so that each exclusion is justified (by an issue) in testspecs-review
  P1  REVIEW  a reference parameter whose null behavior is not stated: under nullable_by_default, the parameter is
              neither marked nullable/non_null nor, in the spec, compared with null, named in \\nonnullelements,
              stored by identity (x == p) or passed to standardThrowable*
  R1  REVIEW  a method returning a reference whose result's identity is not stated: the spec has neither
              \\fresh(\\result) nor '\\result ==' (an equality with an argument, a field or a constant)
  R2  REVIEW  under nullable_by_default, a method returning a reference whose nullness is not stated: neither
              marked nullable/non_null nor, in the spec, '\\result ==' or '\\result !=' (an equality
              carries the other side's nullness) or \\fresh(\\result)
  X1  ERROR   (exception classes: proper subclasses of Throwable) the class follows the exception template
              (OpenJMLTest/testspecs/README, tools/jml_exception.py): nullable_by_default; every constructor has a
              'normal_behavior' case marked pure whose postcondition uses standardThrowable or
              standardThrowableUnspecifiedMessage or standardThrowableOwnCause (or states _message), on a //-RAC@ line
  X2  REVIEW  (exception classes) a private field declared in the .jml without spec_public (the template
              exposes extra state with //@ spec_public rather than a model field)

Limits (what the checks cannot see; revise them as the checks improve):
  - Non-public classes (e.g. java.lang.AbstractStringBuilder) are skipped, so their methods are reviewed only where
    a public subclass redeclares them.
  - A class whose .jml has errors is reported as such and not reviewed: specs cannot be loaded after a compile
    error (#1142).
  - T2 matches a call by the declaring class of the method javac resolves. A call through a subclass's static type
    to a method that the subclass overrides does not count for this class; accept such a finding in
    testspecs-review.
  - T3 reads checks line by line: a check spread over several lines, or inside a block comment, is not seen.
  - T4 looks for a null literal argument anywhere in the test's text, not for a null reaching a given parameter.
  - P1, R1 and R2 are textual heuristics over the pretty-printed spec, so they can be wrong both ways (hence
    REVIEW). Methods that override a supertype method are not checked, since their specs are partly inherited.
  - V2 lists exclusions without reading their reasons: the reason belongs in testspecs-review.
  - Specs are not checked for correctness or provability; SpecsEsc, SpecsRac and SpecsVerify do that.
"""

import glob
import importlib.util
import json
import os
import re
import subprocess
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(TOOLS)
SPECS = os.path.realpath(os.path.join(ROOT, '..', 'Specs', 'specs'))
TESTSPECS = os.path.join(ROOT, 'OpenJMLTest', 'testspecs')
REVIEWOK = os.path.join(ROOT, 'OpenJMLTest', 'testspecs-review')
SRC = os.path.join(ROOT, 'OpenJMLsrc')
HELPER = os.path.join(TOOLS, 'jml_review', 'JmlMembers.java')
SERIALIZATION = {'readObject', 'writeObject', 'readObjectNoData', 'readResolve', 'writeReplace'}

sys.dont_write_bytecode = True  # no __pycache__ in tools/
_spec = importlib.util.spec_from_file_location('jml_wrong', os.path.join(TOOLS, 'jml_wrong.py'))
jml_wrong = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(jml_wrong)


def helper(args):
    """Runs JmlMembers with the built OpenJML JDK; returns its stdout lines"""
    java = glob.glob(os.path.join(SRC, 'build', '*', 'jdk', 'bin', 'java'))
    if not java:
        sys.exit('no built OpenJML JDK under ' + SRC + '/build')
    exports = subprocess.run(['bash', '-c', '. "$INSTALL/setup-exports"; echo $OPENJML_EXPORTS'],
                             env=dict(os.environ, INSTALL=SRC), capture_output=True, text=True).stdout.split()
    env = dict(os.environ, NOJML='1', OPENJML_SPECS=SPECS)
    cmd = [java[0], '--patch-module=jdk.compiler=' + os.path.join(SRC, 'libs', 'jSMTLIB.jar')] + exports + [HELPER] + args
    r = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit('JmlMembers failed:\n' + r.stderr[-3000:])
    return r.stdout.splitlines()


def jml_classes():
    out = []
    for f in glob.glob(os.path.join(SPECS, '**', '*.jml'), recursive=True):
        fq = os.path.relpath(f, SPECS)[:-4].replace(os.sep, '.')
        if fq.startswith(('java.', 'javax.')):
            out.append(fq)
    return sorted(out)


def dashed(fq):
    return fq.replace('.', '-')


def specs_folder(fq):
    """The class folder in testspecs, testspecs/<group>/<dashed class>, in whichever group holds it"""
    for g in sorted(os.listdir(TESTSPECS)):
        d = os.path.join(TESTSPECS, g, dashed(fq))
        if os.path.isdir(d):
            return d
    return os.path.join(TESTSPECS, 'other', dashed(fq))


def client_tests(fq):
    """The client tests of the class: the one in its folder and those in <dashed class>-<part>, for split tests"""
    d = specs_folder(fq)
    return sorted(glob.glob(os.path.join(d, 'Test*.java')) + glob.glob(os.path.join(d + '-[a-z]*', 'Test*.java')))


def read_lines(path):
    return open(path).read().splitlines() if os.path.exists(path) else []


def accepted_list(fq):
    out = []
    for line in read_lines(os.path.join(REVIEWOK, fq)):
        line = line.split('#', 1)[0].strip()
        if line:
            cid, _, subj = line.partition(' ')
            out.append((cid, subj.strip()))
    return out


def null_stated(spec, name):
    """True if the spec states what a null value of parameter 'name' does: compares it with null, requires its
    elements non-null, stores it by identity (x == name), or passes it to standardThrowable*, which stores it"""
    n = re.escape(name)
    return re.search(r'\b' + n + r'\s*[!=]=\s*null\b|\bnull\s*[!=]=\s*' + n + r'\b|\\nonnullelements\(\s*' + n + r'\b'
                     + r'|==\s*' + n + r'\s*[;)&|]|\b' + n + r'\s*==(?!\s*null)'
                     + r'|standardThrowable\w*\([^;]*\b' + n + r'\b', spec)


NULLMODS = {'nullable', 'non_null', '@org.jmlspecs.annotation.Nullable', '@org.jmlspecs.annotation.NonNull',
            '@Nullable', '@NonNull'}


def feasible_at_return(golden, name):
    """Whether every proof of the method in the expected ESC output has feasibility checks at returns, all of them OK"""
    proofs = re.findall(r'Starting proof of [\w.$]+\.' + name + r'\(.*?\n(.*?)Completed proof of [\w.$]+\.' + name + r'\(', golden, re.S)
    checks = [re.findall(r'Feasibility check - at .*?return.*? : (.*)', p) for p in proofs]
    return bool(checks) and all(c and all(r.strip() == 'OK' for r in c) for c in checks)


def review(info, calls_by_file):
    """Returns the findings for one class: a list of (level, check id, subject, detail)"""
    fq = info['class']
    f = []
    members = [m for m in info['members'] if m['access'] in ('public', 'protected') and not m['jmlOnly']
               and not m['deprecated']]
    declared_file = [l.strip() for l in read_lines(os.path.join(specs_folder(fq), 'declared')) if l.strip()]
    nullable = info['nullDefault'] == 'nullable'

    # N1
    if info['nullDefault'] is None:
        f.append(('ERROR', 'N1', '-', 'the .jml states neither nullable_by_default nor non_null_by_default'))

    # D1, S1
    for m in members:
        name = m['name']
        if not m['declared']:
            known = name in declared_file or ('class ' + name.rsplit('.', 1)[-1]) in declared_file
            f.append(('NOTE' if known else 'ERROR', 'D1', name, 'not declared in the .jml'
                      + (' (listed in declared)' if known else '')))
        elif m['kind'] in ('method', 'constructor') and not m['overrides'] and not m.get('hasCases'):
            known = ('unspecified ' + name) in declared_file
            only_mods = bool(m.get('mods'))
            level = 'NOTE' if known else 'REVIEW' if only_mods else 'ERROR'
            f.append((level, 'S1', name, 'no specification case' + (' (only modifiers)' if only_mods else '')
                      + (' (listed as unspecified)' if known else '')))

    # T1 - T4
    tests = client_tests(fq)
    if not tests:
        f.append(('ERROR', 'T1', '-', 'no client test in ' + os.path.relpath(specs_folder(fq), os.path.dirname(TESTSPECS))))
    else:
        calls = set().union(*(calls_by_file.get(t, set()) for t in tests))
        for m in members:
            if m['kind'] in ('method', 'constructor') and m['declared'] and (m.get('hasCases') or m.get('mods')):
                if m['owner'] + '#' + m['erased'] not in calls:
                    f.append(('ERROR', 'T2', m['name'], 'not called by the client test'))
        src = '\n'.join(open(t).read() for t in tests)
        meths = [m for t in tests for m in jml_wrong.methods(open(t).read())]
        names = {n for _, _, n, _ in meths}
        golden = '\n'.join('\n'.join(read_lines(os.path.join(os.path.dirname(t), 'expected'))) for t in tests)
        for _, _, n, t in meths:
            if n == 'main' or n.startswith('wrong_'):
                continue
            body = re.sub(r'/\*.*?\*/', '', t, flags=re.S)
            checks = [l for l in body.split('\n') if re.match(r'\s*//(-RAC)?@\s*check\b', l) and 'check false;' not in l]
            if checks:
                # the twin, or its parts wrong_<n>_1, wrong_<n>_2, ... with one check each
                twins = [x for x in names if re.fullmatch('wrong_' + n + r'(_\d+)?', x)]
                uncalled = [x for x in twins if not any(re.search(r'\b' + x + r'\s*\(', t2) for _, _, n2, t2 in meths if n2 != x)]
                if not twins and not feasible_at_return(golden, n) and not re.search(r'@(\S+\.)?SkipEsc\b', t):
                    f.append(('ERROR', 'T3', n, 'has checks but neither a feasible return in expected nor a wrong_' + n + ' twin'))
                for x in sorted(uncalled):
                    f.append(('ERROR', 'T3', n, 'nothing calls ' + x))
        refparams = any(p['ref'] for m in members if m['kind'] in ('method', 'constructor') and m['declared']
                        for p in m.get('params', []))
        if nullable and refparams and not re.search(r'[(,]\s*(\([\w.<>\[\]]+\)\s*)?null\s*[,)]', src):
            f.append(('REVIEW', 'T4', '-', 'the client test never passes null as an argument'))

    # V1, V2
    has_code = not info['interface'] or any(m['kind'] == 'method' and not m.get('abstract', False) and m['static']
                                             for m in members)
    if not os.path.exists(os.path.join(specs_folder(fq), 'expected-verify')):
        if has_code:
            f.append(('ERROR', 'V1', '-', 'no SpecsVerify entry (expected-verify in testspecs/<group>/' + dashed(fq) + ')'))
    else:
        for line in read_lines(os.path.join(specs_folder(fq), 'options-verify')):
            m = re.match(r'--exclude=(.*)', line.strip())
            if m:
                for x in re.split(r'[,;]', m.group(1)):
                    if x and x not in SERIALIZATION:
                        f.append(('REVIEW', 'V2', x, 'excluded from SpecsVerify'))

    # P1, R1, R2
    for m in members:
        if m['kind'] not in ('method', 'constructor') or not m['declared'] or m['overrides']:
            continue
        spec = m.get('spec', '')
        mods = set(m.get('mods', []))
        if nullable:
            for p in m.get('params', []):
                if p['ref'] and not (set(p['mods']) & NULLMODS) and not null_stated(spec, p['name']):
                    f.append(('REVIEW', 'P1', m['name'] + ' ' + p['name'], 'null behavior of the parameter is not stated'))
        if m['kind'] == 'method' and m['returnRef'] and m.get('hasCases'):
            if not re.search(r'\\fresh\(\s*\\result\b|\\result\s*==', spec):
                f.append(('REVIEW', 'R1', m['name'], 'neither \\fresh(\\result) nor \\result == is stated'))
            if nullable and not (mods & NULLMODS) and not re.search(r'\\result\s*[!=]=|\\fresh\(\s*\\result', spec):
                f.append(('REVIEW', 'R2', m['name'], 'nullness of the result is not stated'))

    # X1, X2
    if info.get('throwable') and fq != 'java.lang.Throwable':
        text = open(info['jmlFile']).read()
        if not nullable:
            f.append(('ERROR', 'X1', '-', 'an exception .jml must be nullable_by_default'))
        for m in members:
            if m['kind'] != 'constructor' or not m['declared']:
                continue
            spec = m.get('spec', '')
            problems = []
            if 'normal_behavior' not in spec:
                problems.append('no normal_behavior case')
            if 'pure' not in m.get('mods', []):
                problems.append('not pure')
            if not re.search(r'standardThrowable(UnspecifiedMessage|OwnCause)?\(|_message\b|\bmessageOf\(', spec):
                problems.append('no standardThrowable postcondition')
            if problems:
                f.append(('ERROR', 'X1', m['name'], '; '.join(problems)))
        if re.search(r'^\s*//@\s*ensures\s+standardThrowable', text, re.M):
            f.append(('ERROR', 'X1', '-', 'a standardThrowable postcondition on a //@ line instead of //-RAC@'))
        for m in info['members']:
            if m['kind'] == 'field' and m['access'] == 'private' and m['declared'] and not m['jmlOnly'] \
                    and 'spec_public' not in m.get('mods', []):
                f.append(('REVIEW', 'X2', m['name'], 'private field declared without spec_public'))
    return f


def is_accepted(finding, acc):
    _, cid, subj, _ = finding
    return any(c == cid and (s == '*' or s == subj) for c, s in acc)


def inventory(reviewed, all_jml):
    """Lines for the public classes of exported packages without a .jml, in the modules of the reviewed classes"""
    lines = helper(['--inventory', 'java.base', 'java.desktop'])
    by_pkg = {}
    for l in lines:
        parts = l.split()
        mod, cn, dep = parts[0], parts[1], len(parts) > 2
        by_pkg.setdefault((mod, cn.rsplit('.', 1)[0]), []).append((cn, dep))
    jml = set(all_jml)
    out = []
    for (mod, pkg), cs in sorted(by_pkg.items()):
        live = [c for c, dep in cs if not dep]
        missing = [c for c in live if c not in jml]
        if not missing:
            continue
        if len(missing) == len(live):
            out.append(f'  {mod} {pkg}: no .jml ({len(live)} public classes)')
        else:
            out.append(f'  {mod} {pkg}: {len(missing)} of {len(live)} public classes have no .jml: '
                       + ', '.join(c.rsplit('.', 1)[1] for c in missing))
    return out


def main(argv):
    opts = {a for a in argv if a.startswith('--')}
    classes = [a for a in argv if not a.startswith('--')]
    all_jml = jml_classes()
    if '--all' in opts:
        classes = all_jml
    if not classes and '--inventory' not in opts:
        sys.exit(__doc__)
    infos = [json.loads(l) for l in helper(['--members'] + classes)] if classes else []
    tests = [t for i in infos for t in client_tests(i['class'])
             if not i.get('error') and not i.get('skip') and not i['deprecated']]
    calls_by_file = {}
    for l in helper(['--calls'] + tests) if tests else []:
        d = json.loads(l)
        calls_by_file[d['file']] = set(d['calls'])
    errors, skipped, rows = 0, [], []
    for info in infos:
        fq = info['class']
        if info.get('skip'):
            skipped.append(fq + ' (' + info['skip'] + ')')
            continue
        if info.get('error'):
            print(f'{fq}: {info["error"]}')
            errors += 1
            continue
        if info['deprecated']:
            skipped.append(fq)
            continue
        acc = accepted_list(fq)
        findings = review(info, calls_by_file)
        shown = [x for x in findings if '--accepted' in opts or not is_accepted(x, acc)]
        open_f = [x for x in findings if not is_accepted(x, acc)]
        counts = {lv: sum(1 for x in open_f if x[0] == lv) for lv in ('ERROR', 'REVIEW', 'NOTE')}
        rows.append((fq, counts, len(findings) - len(open_f)))
        errors += counts['ERROR']
        if shown and not ('--problems' in opts and not any(x[0] != 'NOTE' for x in open_f)):
            print(fq)
            for x in sorted(shown, key=lambda x: (x[1], x[2])):
                tag = ' (accepted)' if is_accepted(x, acc) else ''
                print(f'  {x[0]:6} {x[1]} {x[2]}: {x[3]}{tag}')
    print('\nSummary: class, open ERROR / REVIEW / NOTE findings, accepted findings')
    for fq, c, a in rows:
        if '--problems' not in opts or c['ERROR'] or c['REVIEW']:
            print(f'  {fq:60} {c["ERROR"]:3} {c["REVIEW"]:3} {c["NOTE"]:3} {a:3}')
    tot = {lv: sum(c[lv] for _, c, _ in rows) for lv in ('ERROR', 'REVIEW', 'NOTE')}
    print(f'  {len(rows)} classes reviewed: {tot["ERROR"]} ERROR, {tot["REVIEW"]} REVIEW, {tot["NOTE"]} NOTE')
    if skipped:
        print('  skipped (deprecated unless marked): ' + ', '.join(skipped))
    if '--inventory' in opts:
        print('\nPublic classes of exported packages without a .jml (deprecated classes omitted):')
        print('\n'.join(inventory(classes, all_jml)))
    return 1 if errors else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
