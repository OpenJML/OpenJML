#!/usr/bin/env python3
"""Adds wrong_ twins to Specs client tests (OpenJMLTest/testspecs/*/*/Test*.java).

For each static test method (other than main) with JML checks, adds a copy named wrong_<name> whose
checks are negated, and a call to it after each call of the original. A correct check that ESC proves
and RAC finds true has a negation that ESC cannot prove and RAC finds false, so the twins show the
specs are not vacuous and that wrong claims about the class are rejected.

Usage: jml_wrong.py [--assert-to-check] Test*.java...
  Rewrites each file in place, replacing any earlier twins. Multi-line checks are not negated;
  they are reported for hand work. --assert-to-check first turns '//@ assert' into '//@ check'.
"""
import re
import sys

CHECK = re.compile(r'^(\s*)(//(?:-RAC)?@\s*check\s+)(.*);(\s*(?://.*)?)$')


def negate(p):
    p = p.strip()
    m = re.fullmatch(r'([\w.()"\[\]]+) (==|!=) ([\w.()"\[\]-]+)', p)
    if m:
        return f'{m.group(1)} {"!=" if m.group(2) == "==" else "=="} {m.group(3)}'
    if re.fullmatch(r'!?[\w.]+(\([\w., ]*\))?', p):
        return p[1:] if p.startswith('!') else '!' + p
    return f'!({p})'


def body_end(src, i):
    depth = 0
    for j in range(i, len(src)):
        if src[j] == '{':
            depth += 1
        elif src[j] == '}':
            depth -= 1
            if depth == 0:
                return j + 1
    raise ValueError('unbalanced braces')


def methods(src):
    """(start, end, name, text) of each static method, start including its preceding annotations."""
    out = []
    for m in re.finditer(r'^([ \t]*)(?:/\*@[^*]*\*/\s*)?(?:public |private |protected )?static\s+(?:<[^>]*>\s*)?[\w<>\[\], .?]+?\s+(\w+)\s*\([^)]*\)\s*(?:throws [^{]*)?\{', src, re.M):
        start = m.start()
        # include annotation lines directly above
        while True:
            prev = src.rfind('\n', 0, start - 1)
            line = src[prev + 1:start - 1] if start > 0 else ''
            if re.fullmatch(r'\s*@[\w.]+(\(.*\))?\s*', line):
                start = prev + 1
            else:
                break
        end = body_end(src, m.end() - 1)
        if end < len(src) and src[end] == '\n':
            end += 1
        out.append((start, end, m.group(2), src[start:end]))
    return out


def strip_twins(src):
    for start, end, name, text in reversed(methods(src)):
        if name.startswith('wrong_'):
            s = start
            if src[s - 2:s] == '\n\n':
                s -= 1
            src = src[:s] + src[end:]
    return re.sub(r'^[ \t]*wrong_\w+\(.*\);[ \t]*\n', '', src, flags=re.M)


def add_wrong(src, path):
    src = strip_twins(src)
    twins, names, problems = [], [], []
    for start, end, name, text in methods(src):
        if name == 'main' or not re.search(r'//(?:-RAC)?@\s*check', text):
            continue
        lines = text.split('\n')
        out = []
        for k, l in enumerate(lines):
            m = CHECK.match(l)
            if re.match(r'\s*//(?:-RAC)?@\s*show\b', l):
                continue  # a show reports on every failed check, and every twin check fails
            if m and m.group(3).strip() == 'false':
                out.append(l)  # marks unreachable code; stays as is
            elif m:
                out.append(f'{m.group(1)}{m.group(2)}{negate(m.group(3))};')
            else:
                if re.search(r'//(?:-RAC)?@\s*check', l):
                    problems.append(f'{path}: multi-line check in {name}: {l.strip()}')
                out.append(l)
        t = '\n'.join(out)
        t = re.sub(r'\b' + name + r'(\s*\()', 'wrong_' + name + r'\1', t, count=1)
        twins.append(t)
        names.append(name)
    for name in names:
        src, n = re.subn(r'^([ \t]*)' + name + r'(\(.*\);)[ \t]*\n',
                         lambda m: m.group(0) + m.group(1) + 'wrong_' + name + m.group(2) + '\n', src, flags=re.M)
        if n == 0:
            problems.append(f'{path}: no call of {name} found')
    if not twins:
        return src, problems
    i = src.rindex('}')
    src = src[:i].rstrip('\n') + '\n\n' + '\n'.join(t.rstrip('\n') + '\n' for t in twins) + '}\n'
    return re.sub(r'\n\n\n+', '\n\n', src), problems


def main(args):
    a2c = '--assert-to-check' in args
    allp = []
    for f in [a for a in args if not a.startswith('--')]:
        src = open(f).read()
        if a2c:
            src = re.sub(r'//@(\s*)assert\b', r'//@\1check', src)
        src, problems = add_wrong(src, f)
        open(f, 'w').write(src)
        allp += problems
    for p in allp:
        print(p)


if __name__ == '__main__':
    main(sys.argv[1:])
