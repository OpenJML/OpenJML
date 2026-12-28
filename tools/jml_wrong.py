#!/usr/bin/env python3
"""Adds wrong_ twins to Specs client tests (OpenJMLTest/testspecs/*/*/Test*.java).

For each static test method (other than main) with JML checks, adds a copy named wrong_<name> whose
checks are negated, and a call to it after each call of the original. A correct check that ESC proves
and RAC finds true has a negation that ESC cannot prove and RAC finds false, so the twins show the
specs are not vacuous and that wrong claims about the class are rejected.

ESC can report the failures of one method in any order, so a twin with several checks is split into methods
wrong_<name>_1, wrong_<name>_2, ... with one check each, which keeps the expected output stable.

Usage: jml_wrong.py [--assert-to-check | --split] Test*.java...
  Rewrites each file in place, replacing any earlier twins. Multi-line checks are not negated;
  they are reported for hand work. --assert-to-check first turns '//@ assert' into '//@ check'.
  --split only splits the twins that are there, which may be edited by hand, and does not generate any.
  A check at the end of a line of code is moved to its own line. A nested class Wrong<name>, whose constructors have
  several failing checks, becomes classes Wrong<name>_1, Wrong<name>_2, ..., the k-th with the k-th check of each
  constructor.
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
    for m in re.finditer(r'^([ \t]*)(?:/\*@[^*]*\*/\s*)*(?:public |private |protected )?static\s+(?:<[^>]*>\s*)?[\w<>\[\], .?]+?\s+(\w+)\s*\([^)]*\)\s*(?:throws [^{]*)?\{', src, re.M):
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


def has_call(expr):
    """Whether the expression calls a method, other than a constructor or getMessage()"""
    expr = expr.replace('.getMessage()', '')
    return bool(re.search(r'\w\s*\(', re.sub(r'\bnew\s+[\w.]+\s*(?:<[^()]*>)?\s*\(', '(', expr)))


def drop_unused(lines):
    """The lines without the declarations of local variables that are not used and whose initializers call no methods
    (a call may have side effects)"""
    out = list(lines)
    while True:
        for i, l in enumerate(out):
            m = re.match(r'\s+(?:/\*@ \w+ \*/ )?[\w.<>\[\]]+ (\w+) = (.*);$', l)
            if m and l.count('{') == 0 and not has_call(m.group(2)) and not re.search(r'(?<![\w.])' + m.group(1) + r'\b', '\n'.join(out[:i] + out[i + 1:])):
                del out[i]
                break
        else:
            return out


def split_one(text, name, k):
    """The k-th part of the twin: its k-th check, and the code that check needs"""
    lines = text.rstrip('\n').split('\n')
    out, depth, seen, last, kept = [], 0, 0, None, None
    for l in lines:
        if is_failing_check(l):
            seen += 1
            if seen != k:
                continue
            last, kept = depth, len(out)
        depth += l.count('{') - l.count('}')
        out.append(l)
    if last == 1:
        # straight-line code: what follows the check is not needed
        out = out[:kept + 1] + [re.match(r'\s*', lines[-1]).group(0) + '}']
    # comments and blank lines, except a comment directly above the check
    first = kept
    while first > 0 and re.match(r'\s*//(?!(?:[-+]\w+)?@)', out[first - 1]):
        first -= 1
    out = [l for i, l in enumerate(out) if first <= i <= kept or not re.match(r'\s*(//(?!(?:[-+]\w+)?@).*)?$', l)]
    out = drop_unused(out)
    return re.sub(r'\b' + name + r'(\s*\()', f'{name}_{k}' + r'\1', '\n'.join(out), count=1) + '\n'


def own_lines(text):
    """Moves each check that follows code on its line to a line of its own"""
    return re.sub(r'^([ \t]*)(\S.*?;)[ \t]*(//(?:-RAC)?@[ \t]*check\b.*)$',
                  lambda m: m.group(0) if m.group(2).startswith('//') else f'{m.group(1)}{m.group(2)}\n{m.group(1)}{m.group(3)}',
                  text, flags=re.M)


def split_classes(src):
    """Splits each nested class Wrong<name> into classes whose constructors have at most one failing check each"""
    for m in reversed(list(re.finditer(r'^[ \t]*static class (Wrong\w+)\b[^{]*\{', src, re.M))):
        name = m.group(1)
        end = body_end(src, m.end() - 1)
        text = own_lines(src[m.start():end])
        starts = [c.start() for c in re.finditer(r'^[ \t]*(?:public |protected )?' + name + r'\([^)]*\)[^{;]*\{', text, re.M)]
        ctors = [(b, body_end(text, text.index('{', b))) for b in starts]
        n = max([sum(map(is_failing_check, text[b:e].split('\n'))) for b, e in ctors] or [0])
        if n < 2:
            continue
        parts = []
        for k in range(1, n + 1):
            t = text
            for b, e in reversed(ctors):
                seen, out = 0, []
                for l in text[b:e].split('\n'):
                    if is_failing_check(l):
                        seen += 1
                        if seen != k:
                            continue
                    out.append(l)
                t = t[:b] + '\n'.join(drop_unused(out)) + t[e:]
            parts.append(re.sub(r'\b' + name + r'\b', f'{name}_{k}', t))
        rest = re.sub(r'^.*\bnew ' + name + r'\(.*\n',
                      lambda c: ''.join(c.group(0).replace('new ' + name + '(', f'new {name}_{k}(') for k in range(1, n + 1)),
                      src[end:], flags=re.M)
        src = src[:m.start()] + '\n\n'.join(parts) + rest
    return src


def is_failing_check(line):
    m = CHECK.match(line)
    return bool(m) and m.group(3).strip() != 'false'


def has_check(line):
    """Whether the line has a check that is not commented out, as in '// FIXME: //@ check p;' """
    return bool(re.search(r'//(?:[-+]\w+)?@\s*check', line)) and not re.match(r'\s*//(?!(?:[-+]\w+)?@)', line)


def split_twins(src, path):
    """Splits each twin that has more than one check"""
    problems, parts = [], []
    src = split_classes(src)
    for start, end, name, text in reversed(methods(src)):
        if name.startswith('wrong_'):
            text = own_lines(text)
        n = sum(map(is_failing_check, text.split('\n')))
        if not name.startswith('wrong_') or n < 2:
            continue
        # RAC-only blocks are not negated; the original method has them too
        blocks = re.findall(r'^[ \t]*/\*\+RAC@.*?\*/[ \t]*\n', text, re.M | re.S)
        rest = text
        for b in blocks:
            if src.count(b) > text.count(b):
                rest = rest.replace(b, '')
        if '/*+RAC@' in rest or any(has_check(l) and not CHECK.match(l) for l in rest.split('\n')):
            problems.append(f'{path}: {name} not split: it has a check that is not a one-line check')
            continue
        src = src[:start] + '\n'.join(split_one(rest, name, k) for k in range(1, n + 1)) + src[end:]
        parts.append((name, n))
    # the calls last, as they change the positions of the methods
    for name, n in parts:
        src, calls = re.subn(r'^([ \t]*)' + name + r'(\(.*\);)[ \t]*\n',
                             lambda m: ''.join(f'{m.group(1)}{name}_{k}{m.group(2)}\n' for k in range(1, n + 1)), src, flags=re.M)
        if calls == 0:
            problems.append(f'{path}: no call of {name} found')
    return src, problems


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
        problems = []
        if '--split' not in args:
            src, problems = add_wrong(src, f)
        src, more = split_twins(src, f)
        problems += more
        open(f, 'w').write(src)
        allp += problems
    for p in allp:
        print(p)


if __name__ == '__main__':
    main(sys.argv[1:])
