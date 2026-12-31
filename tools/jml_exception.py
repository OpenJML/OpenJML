#!/usr/bin/env python3
"""Generate the client test program (testspecs/<group>/<pkg-class>/) for a library exception class (#1099).

Usage: jml_exception.py [--force] <specs-dir> <testspecs-dir> <fully.qualified.Class>...
       jml_exception.py --wrong <Test*.java>...
       jml_exception.py --jml <jdk-src-classes-dir> <specs-dir> <fully.qualified.Class>...

The checks are derived from each constructor's postcondition in the .jml (standardThrowable*, `_message != null`),
so SpecsEsc proves them from the specs and SpecsRac validates them against the JDK class. Each constructor gets its
own test method: one call with non-null reference arguments (checking getMessage, getCause and whether initCause
is still allowed), then one call per reference argument passed as null. Constructors of an abstract class, and
protected constructors, are exercised through a nested subclass whose constructor states the checks.
Each test method M with checks gets twins wrong_M_1, wrong_M_2, ..., each with one of the checks, negated (wrong_M if
there is just one): ESC must report each as unprovable, and RAC reports each as false at run time. There is one failure
per method because ESC can report the failures of a method in any order. A nested subclass Sub similarly gets the twins
WrongSub_1, .... --wrong (re)derives these twins in an existing, possibly hand-edited, file.
--jml writes the template .jml for an exception class whose public and protected members are only constructors
that pass their arguments (or null) straight to super(...); each spec follows from the super call. Any other class
is reported and left unchanged, to be written by hand.
Constructors or methods the generator cannot handle (other postconditions, other parameter types, getters and
other methods) are reported and left as a TODO in the output, to be written by hand.

Patterns that need a custom spec. The template says that the message, cause and "initCause still allowed" are just what
super(...) was given. That is wrong or too weak in these cases. --jml reports 1-6 as hand work, but NOT 7: check the
superclass before accepting its output.
1. Extra state with getters: `//@ spec_public` on the private field; constructors and getters state it. If a constructor
   dereferences an argument (parsedData.toString()), add `recommends arg != null else NullPointerException`.
   E.g. MissingResourceException; to do: DateTimeParseException.
2. getMessage() computed from fields: standardThrowableUnspecifiedMessage in the constructors, never standardThrowable(s).
   Give the text with `represents` for _hasMessage and _message only if the message is null until the constructor assigns
   the field; otherwise the constructor is infeasible (#1419), so leave the text unspecified.
   E.g. MissingFormatArgumentException (represents), URISyntaxException (unspecified); to do: PatternSyntaxException.
3. As 2, but a field is public and mutable: it must also be `in _hasMessage, _hasLocalizedMessage`, or ESC proves that
   the message survives an assignment to it (#1244). E.g. InvalidClassException.
4. getCause() overridden to return a field: the field is `in _cause`, with `private represents _cause = field`.
   E.g. InvocationTargetException, WriteAbortedException.
5. Message computed from another object (detail.getMessage(), cause.toString()): leave it unspecified. A change inside that
   object is not covered by any data group here (#1502). E.g. RemoteException.
6. Constructor that calls initCause, even initCause(null): the cause is then set, so use the forms with a cause argument,
   standardThrowable(s, null). ESC may not prove such a constructor, since initCause may change the message.
   E.g. ExceptionInInitializerError.
7. Superclass that is itself one of these: the constructors only call super(...), so --jml writes the template, but the spec
   must follow the superclass's constructor spec. E.g. java.rmi.NoSuchObjectException(s) extends RemoteException, which
   has already set the cause: standardThrowable(s) would wrongly say that initCause is still allowed.
Methods that cannot be verified against the JDK code get a FIXME comment with the reason in the .jml, and an --exclude in
options-verify. The client test of a custom spec is also partly by hand: check each getter, null arguments, and for 3
that an assignment to the field loses the old message (test/gitbug1244).
"""

import os
import re
import sys

sys.dont_write_bytecode = True  # no __pycache__ in tools
import jml_wrong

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
    im = re.search(r'^import\s+([\w.]+\.' + re.escape(sup) + r')\s*;', text, re.M)
    if '.' not in sup and im:
        sup = im.group(1)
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


def check_lines(cs, recv, indent, k):
    """The check statements. A message is compared with equals, through a local variable msg<k>: the specs give its
    characters but, for an object whose exact class is not known, not which String object it is."""
    out = []
    for x in cs:
        get = recv + '.getMessage()'
        if get in x:
            v = f'msg{k}'
            out.append(f'{indent}/*@ nullable */ String {v} = {get};\n')
            m = re.fullmatch(re.escape(get) + r' == (.+)', x)
            if m and m.group(1).startswith('"'):
                x = f'{v}.equals({m.group(1)})'
            elif m and m.group(1) != 'null':
                x = f'({m.group(1)} == null ? {v} == null : {m.group(1)}.equals({v}))'
            else:
                x = x.replace(get, v)
        out.append(f'{indent}//@ check {x};\n')
    return out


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
                            + ''.join(check_lines(cs, 'this', '            ', 0)) + '        }\n')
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
                body += check_lines(cs, v, '        ', i)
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
    # the existing class folder, in whichever group holds it, else a new one in group 'other'
    name = fq.replace('.', '-')
    d = next((os.path.join(tdir, g, name) for g in sorted(os.listdir(tdir))
              if os.path.isdir(os.path.join(tdir, g, name))), os.path.join(tdir, 'other', name))
    f = os.path.join(d, f'Test{cls}.java')
    if os.path.exists(f) and not force:
        print(f'{fq}: exists, skipped')
        return
    os.makedirs(d, exist_ok=True)
    open(f, 'w').write(add_wrong(src, f))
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


def add_wrong(src, path):
    """Adds (or replaces) the wrong_ twins of the test methods and the WrongSub twins of a nested Sub, one check in each."""
    src = re.sub(r'\n    public static void wrong_\w+\(\) \{\n.*?\n    \}\n', '\n', src, flags=re.S)
    src = re.sub(r'\n    static class WrongSub(?:_\d+)? .*?\n    \}\n', '\n', src, flags=re.S)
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
    src, problems = jml_wrong.split_twins(re.sub(r'\n\n\n+', '\n\n', src), path)
    for p in problems:
        print(p)
    return src


def strip_java_comments(src):
    src = re.sub(r'/\*.*?\*/', '', src, flags=re.S)
    return re.sub(r'//[^\n]*', '', src)


def body_end(src, i):
    """Index just past the brace block starting at src[i] == '{'"""
    depth = 0
    for j in range(i, len(src)):
        if src[j] == '{':
            depth += 1
        elif src[j] == '}':
            depth -= 1
            if depth == 0:
                return j + 1
    raise ValueError('unbalanced braces')


def jml_for(jdk, fq):
    """The template .jml text for class fq, or (None, reason) if it needs hand work."""
    pkg, cls = fq.rsplit('.', 1)
    path = os.path.join(jdk, fq.replace('.', '/') + '.java')
    if not os.path.exists(path):
        return None, 'no source in ' + jdk
    raw = open(path).read()
    src = strip_java_comments(raw)
    m = re.search(r'^((?:@\w+(?:\([^)]*\))?\s*)*)public\s+([\w\s-]*?)class\s+' + cls
                  + r'\s+extends\s+([\w.]+)\s*(permits\s+[\w\s,.]+)?\{', src, re.M)
    if not m:
        return None, 'class declaration not recognized'
    deprecated = '@Deprecated' in m.group(1)
    if deprecated:
        return None, 'deprecated'
    mods, sup, permits = m.group(2).split(), m.group(3), m.group(4)
    if '.' not in sup:
        im = re.search(r'^import\s+([\w.]+\.' + sup + r')\s*;', src, re.M)
        if im and im.group(1).rsplit('.', 1)[0] not in (pkg, 'java.lang'):
            sup = im.group(1)
    body = src[m.end():]
    ctors, reasons = [], []
    i = 0
    while True:
        cm = re.search(r'(?:^|\n)\s*(public\s+|protected\s+|private\s+|)(?:[\w<>\[\],.?]+\s+)*?(\w+)\s*\(([^)]*)\)\s*(?:throws[^{;]*)?\{', body[i:])
        if not cm:
            break
        start = i + cm.end() - 1
        end = body_end(body, start)
        block = body[start + 1:end - 1].strip()
        i = end
        access = cm.group(1).strip()
        if access == 'private' or (cm.group(2) != cls and not access):
            continue
        if cm.group(2) != cls:
            reasons.append('method ' + cm.group(2))
            continue
        params = []
        for prm in [x.strip() for x in cm.group(3).split(',') if x.strip()]:
            words = re.sub(r'@\w+', '', prm).split()
            params.append((words[-2], words[-1]))
        types = dict((n, t) for t, n in params)
        sm = re.fullmatch(r'super\s*\(([^;]*)\)\s*;', block)
        if block == '':
            args = []
        elif sm:
            args = [a.strip() for a in sm.group(1).split(',') if a.strip()]
        else:
            reasons.append(f'constructor {cls}({", ".join(t for t, n in params)}) body: {" ".join(block.split())[:60]}')
            continue
        targs = []
        for a in args:
            cast = re.fullmatch(r'\((\w+)\)\s*null', a)
            if a in types and types[a] in ('String', 'Throwable', 'boolean'):
                targs.append(a)
            elif cast and cast.group(1) in ('String', 'Throwable'):
                targs.append(a)
            elif a == 'null' and len(args) == 2:
                targs.append(a)
            else:
                targs = None
                break
        if targs is None:
            reasons.append(f'constructor {cls}({", ".join(t for t, n in params)}) super args {args}')
            continue
        ctors.append((access, params, targs))
    for fm in re.finditer(r'^\s*(?:public|protected)\s+[^(){};=]*?\b(\w+)\s*(?:=[^;]*)?;', body, re.M):
        reasons.append('field ' + fm.group(1))
    if reasons:
        return None, '; '.join(reasons)
    out = [f'package {pkg};', '', '//@ nullable_by_default']
    head = ' '.join(['public'] + mods + ['class', cls, 'extends', sup])
    if permits:
        names = [n.strip() for n in permits.split(None, 1)[1].split(',')]
        head += '\n    permits ' + (',\n            '.join(names))
    out.append(head + ' {')
    for access, params, targs in ctors:
        out.append('')
        out.append(f'    //@ {access + " " if access else ""}normal_behavior')
        out.append(f'    //-RAC@   ensures standardThrowable({", ".join(targs)});')
        out.append('    //@ pure')
        out.append(f'    {access + " " if access else ""}{cls}({", ".join(t + " " + n for t, n in params)});')
    out.append('}')
    return '\n'.join(out) + '\n', None


def main(argv):
    if argv and argv[0] == '--jml':
        jdk, specs = argv[1], argv[2]
        for fq in argv[3:]:
            text, reason = jml_for(jdk, fq)
            if text is None:
                print(f'{fq}: by hand: {reason}')
                continue
            open(os.path.join(specs, fq.replace('.', '/') + '.jml'), 'w').write(text)
            print(f'{fq}: written')
        return
    if argv and argv[0] == '--wrong':
        for f in argv[1:]:
            src = add_wrong(open(f).read(), f)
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
