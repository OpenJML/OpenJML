#!/usr/bin/env python3
"""Generate the client test program (testspecs/<pkg-class>/) for a library exception class (#1099).

Usage: jml_exception.py [--force] <specs-dir> <testspecs-dir> <fully.qualified.Class>...
       jml_exception.py --wrong <Test*.java>...

The checks are derived from each constructor's postcondition in the .jml (standardThrowable*, `_message != null`),
so SpecsEsc proves them from the specs and SpecsRac validates them against the JDK class. Each constructor gets its
own test method: one call with non-null reference arguments (checking getMessage, getCause and whether initCause
is still allowed), then one call per reference argument passed as null. Constructors of an abstract class, and
protected constructors, are exercised through a nested subclass whose constructor states the checks.
Each test method M with checks gets a twin wrong_M whose checks are all negated: ESC must report every one of them
as unprovable (a failed check is not assumed afterwards), and RAC reports each as false at run time. A nested
subclass Sub gets the twin WrongSub. --wrong (re)derives these twins in an existing, possibly hand-edited, file.
Constructors or methods the generator cannot handle (other postconditions, other parameter types, getters and
other methods) are reported and left as a TODO in the output, to be written by hand.
"""

import os
import re
import sys

VALUES = {'String': '"m"', 'Throwable': 'c', 'int': '5', 'long': '5L', 'boolean': 'true', 'char': "'x'", 'float': '1.5f', 'double': '1.5'}
STD = re.compile(r'^ensures\s+(standardThrowable(?:UnspecifiedMessage)?)\s*\((.*)\)\s*;$')
IGNORED = re.compile(r'^((public|protected)\s+)?normal_behavior$|^pure$|^ensures\s+_message\s*!=\s*null\s*;$|^$')


def spec_text(ln):
    # the JML content of a spec line, without its comment and RAC markers
    s = re.sub(r'^\s*(//[-+]RAC@|//@|/\*@|@)', '', ln)
    return re.sub(r'@?\*/\s*$', '', s).strip()


def strip_comments(s):
    s = re.sub(r'/\*@?|@?\*/', ' ', s)
    return s


def parse_jml(path, cls):
    """Returns (abstract, superclass, ctors, methods); a ctor is (access, [(type, name)], [spec lines])."""
    lines = open(path).read().split('\n')
    text = '\n'.join(lines)
    m = re.search(r'^public\s+([\w\s-]*?)class\s+' + cls + r'\b(?:<[^>]*>)?\s+extends\s+([\w.]+)', text, re.M)
    if not m:
        raise SystemExit('cannot find class declaration in ' + path)
    abstract = 'abstract' in m.group(1).split()
    sup = m.group(2)
    ctors, methods, spec = [], [], []
    for ln in lines:
        s = ln.strip()
        code = strip_comments(ln)
        cm = re.match(r'\s*(?:\w+\s+)*?(public|protected)\s+(?:[\w@]+\s+)*' + cls + r'\s*\((.*)\)\s*;', code)
        if not cm and (s.startswith('//') or s.startswith('/*') or s.startswith('@') or s.startswith('*')):
            if '@' in s[:8]:
                spec.append(ln)
            continue
        if cm:
            params = []
            for p in [p.strip() for p in cm.group(2).split(',') if p.strip()]:
                p = re.sub(r'\b(final|nullable|non_null)\b', '', p).split()
                params.append((re.sub(r'<.*', '', p[-2]).split('.')[-1], p[-1]))
            ctors.append((cm.group(1), params, spec))
        else:
            mm = re.match(r'\s*(public|protected)\s+[\w<>\[\]?,.\s]*?\b(\w+)\s*\(', code)
            if mm and mm.group(2) != cls:
                methods.append(s)
        if s:
            spec = []
    return abstract, sup, ctors, methods


def checks(spec, args, params, recv):
    """Checks implied by the spec for one call; None if the spec is not one the generator understands."""
    kind = None
    for ln in spec:
        t = spec_text(ln)
        m = STD.match(t)
        if m:
            if kind is not None:
                return None
            kind = (m.group(1), [a.strip() for a in m.group(2).split(',') if a.strip()])
        elif not IGNORED.match(t):
            return None
    if kind is None:
        return None
    env = {n: a for (t, n), a in zip(params, args)}

    def val(e):
        e = re.sub(r'^\((?:String|Throwable)\)\s*', '', e)
        e = env.get(e, e)
        return 'null' if re.fullmatch(r'\(\w+\) null', e) else e
    name, eargs = kind
    out = []
    nonnull = any(re.search(r'ensures\s+_message\s*!=\s*null', ln) for ln in spec)
    if name == 'standardThrowable':
        if len(eargs) == 0:
            msg, cause, causeset = 'null', 'null', False
        elif len(eargs) == 1:
            # one argument: a String message, or a Throwable cause (the message is then cause.toString() or null)
            a = eargs[0]
            ptype = dict((n, t) for t, n in params).get(re.sub(r'^\(\w+\)\s*', '', a))
            if a.startswith('(Throwable)') or ptype == 'Throwable':
                cause, causeset = val(a), True
                msg = None
                v = val(a)
                if v in ('null', 'c'):
                    out.append(f'{recv}.getMessage() {"==" if v == "null" else "!="} null')
                else:
                    out.append(f'({recv}.getMessage() == null) == ({v} == null)')
            else:
                msg, cause, causeset = val(a), 'null', False
        else:
            msg, cause, causeset = val(eargs[0]), val(eargs[1]), True
        if msg is not None:
            out.insert(0, f'{recv}.getMessage() == {msg}')
    else:
        cause = val(eargs[0]) if eargs else 'null'
        causeset = bool(eargs)
        if nonnull:
            out.append(f'{recv}.getMessage() != null')
    out.append(f'{recv}.getCause() == {cause}')
    return out, causeset


def argsets(params):
    base = [VALUES.get(t) for t, n in params]
    if None in base:
        return None
    sets = [base]
    for i, (t, n) in enumerate(params):
        if t in ('String', 'Throwable'):
            sets.append(base[:i] + [f'({t}) null'] + base[i + 1:])
    return sets


def label(params):
    return '_'.join(t for t, n in params) or 'noargs'


def generate(specs, tdir, fq, force):
    pkg, cls = fq.rsplit('.', 1)
    path = os.path.join(specs, pkg.replace('.', '/'), cls + '.jml')
    abstract, sup, ctors, methods = parse_jml(path, cls)
    todo = []
    calls, bodies, subctors = [], [], []
    for access, params, spec in ctors:
        sets = argsets(params)
        if sets is None or checks(spec, sets[0], params, 'e') is None:
            todo.append('constructor ' + cls + '(' + ', '.join(t + ' ' + n for t, n in params) + ')')
            continue
        lab = label(params)
        if abstract or access == 'protected':
            # through a nested subclass: the checks are stated in its constructor, after super(...)
            ps = ', '.join(('/*@ nullable */ ' if t[0].isupper() else '') + t + ' ' + n for t, n in params)
            cs, _ = checks(spec, [n for t, n in params], params, 'this')
            subctors.append(f'        Sub({ps}) {{\n            super({", ".join(n for t, n in params)});\n'
                            + ''.join(f'            //@ check {x};\n' for x in cs) + '        }\n')
            body = []
            for i, a in enumerate(sets):
                body.append(f'        new Sub({", ".join(a)});\n')
            name = 'sub_' + lab
        else:
            body = []
            for i, a in enumerate(sets):
                v = f'e{i}'
                cs, causeset = checks(spec, a, params, v)
                body.append(f'        {cls} {v} = new {cls}({", ".join(a)});\n')
                body += [f'        //@ check {x};\n' for x in cs]
                if i == 0:
                    body.append('        boolean thrown = false;\n'
                                f'        try {{ {v}.initCause(c2); }} catch (IllegalStateException x) {{ thrown = true; }}\n'
                                + (f'        //@ check thrown & {v}.getCause() == {cs[-1].split("== ")[1]};\n' if causeset
                                   else f'        //@ check !thrown & {v}.getCause() == c2;\n'))
            if not any(b.startswith('    public static void construct_') for b in bodies):
                body.append(f'        {sup} s = e0;\n')
            name = 'construct_' + lab
        calls.append(name)
        text = ''.join(body)
        decls = ''.join(f'        Throwable {v} = new RuntimeException();\n' for v in ('c', 'c2')
                        if re.search(r'\b' + v + r'\b', text))
        bodies.append(f'    public static void {name}() {{\n' + decls + text + '    }\n')
    for m in methods:
        todo.append('method ' + m)
    if not ctors:
        todo.append('no public or protected constructors')
    if subctors:
        sub = (f'    static class Sub extends {cls} {{\n' + '\n'.join(subctors) + '    }\n\n')
    else:
        sub = ''
    todotext = ''.join(f'    // TODO hand: {t}\n' for t in todo)
    imp = '' if pkg == 'java.lang' else f'import {pkg}.*;\n\n'
    src = (f'{imp}public class Test{cls} {{\n\n'
           '    @org.jmlspecs.annotation.SkipEsc\n    public static void main(String... args) {\n'
           + ''.join(f'        {c}();\n' for c in calls)
           + '        System.out.println("DONE");\n    }\n\n'
           + sub + todotext + ('\n' if todotext else '') + '\n'.join(bodies) + '}\n')
    d = os.path.join(tdir, fq.replace('.', '-'))
    f = os.path.join(d, f'Test{cls}.java')
    if os.path.exists(f) and not force:
        print(f'{fq}: exists, skipped')
        return
    os.makedirs(d, exist_ok=True)
    open(f, 'w').write(add_wrong(src))
    open(os.path.join(d, 'expected-compile'), 'w').write('')
    open(os.path.join(d, 'expected-run'), 'w').write('OUT:\nDONE\n\nERR:\n')
    print(f'{fq}: generated' + (''.join('\n    TODO ' + t for t in todo)))


def negate(p):
    m = re.fullmatch(r'([\w.()"]+) (==|!=) ([\w.()"]+)', p)
    if m:
        return f'{m.group(1)} {"!=" if m.group(2) == "==" else "=="} {m.group(3)}'
    if re.fullmatch(r'!?\w+', p):
        return p[1:] if p.startswith('!') else '!' + p
    return f'!({p})'


def negate_checks(text):
    return re.sub(r'//@ check (.*);', lambda m: f'//@ check {negate(m.group(1))};', text)


def add_wrong(src):
    """Adds (or replaces) the wrong_ twins of the test methods and the WrongSub twin of a nested Sub."""
    src = re.sub(r'\n    public static void wrong_\w+\(\) \{\n.*?\n    \}\n', '\n', src, flags=re.S)
    src = re.sub(r'\n    static class WrongSub .*?\n    \}\n', '\n', src, flags=re.S)
    src = re.sub(r'        wrong_\w+\(\);\n', '', src)
    meths = re.findall(r'(    (?:@SuppressWarnings\("rawtypes"\)\n    )?public static void (\w+)\(\) \{\n.*?\n    \}\n)', src, re.S)
    twins, calls = [], []
    for text, name in meths:
        if name == 'main':
            continue
        uses_sub = re.search(r'new Sub\(', text)
        if '//@ check' not in text and not uses_sub:
            continue
        t = text.replace(f'void {name}()', f'void wrong_{name}()')
        t = negate_checks(t) if not uses_sub else t.replace('new Sub(', 'new WrongSub(')
        twins.append(t)
        calls.append(f'        wrong_{name}();\n')
    sub = re.search(r'    static class Sub extends .*?\n    \}\n', src, re.S)
    if sub:
        w = negate_checks(sub.group(0)).replace('class Sub ', 'class WrongSub ').replace('        Sub(', '        WrongSub(')
        src = src.replace(sub.group(0), sub.group(0) + '\n' + w)
    src = src.replace('        System.out.println("DONE");', ''.join(calls) + '        System.out.println("DONE");')
    i = src.rindex('}')
    src = src[:i].rstrip('\n') + '\n\n' + '\n'.join(twins) + '}\n'
    return re.sub(r'\n\n\n+', '\n\n', src)


def main(argv):
    if argv and argv[0] == '--wrong':
        for f in argv[1:]:
            src = add_wrong(open(f).read())
            open(f, 'w').write(src)
        return
    force = '--force' in argv
    argv = [a for a in argv if a != '--force']
    if len(argv) < 3:
        raise SystemExit(__doc__)
    for fq in argv[2:]:
        generate(argv[0], argv[1], fq, force)


if __name__ == '__main__':
    main(sys.argv[1:])
