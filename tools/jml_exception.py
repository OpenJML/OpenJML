#!/usr/bin/env python3
"""Generate the client test program (testspecs/<group>/<pkg-class>/) for a library exception class (#1099).

Usage: jml_exception.py [--force] <specs-dir> <testspecs-dir> <fully.qualified.Class>...
       jml_exception.py --wrong <Test*.java>...
       jml_exception.py --jml <jdk-src-classes-dir> <specs-dir> <fully.qualified.Class>...

The checks are derived from each constructor's postcondition in the .jml (standardThrowable*, messageIs, fields and
getters), so SpecsEsc* proves them from the specs and SpecsRac validates them against the JDK class. Each constructor
gets its own test method, with the constructor's parameters, which checks getMessage, getCause, the getters and whether
initCause is still allowed; main calls it with non-null arguments and then with each nullable argument null. An argument
that must not be null has a test null_... of the exception thrown; constant() checks a constant message. Constructors of
an abstract class, and protected constructors, are exercised through a nested subclass whose constructor states the checks.
There are no wrong_ twins: the feasibility check at the return shows that the checks are not vacuous. --wrong
(re)derives the twins in an existing file that has them.
--jml writes the .jml for an exception class whose public and protected members are only constructors, which call
super(...) or this(...) and assign parameters or literals to fields, constants, and getters of such fields. The spec of a
constructor is that of the superclass constructor it calls, read from the superclass's .jml (which must exist: do
superclasses first), with the arguments substituted, and the assignments. Any other class is reported and left
unchanged, to be written by hand.
Postconditions and methods for which the generator writes no check are listed as TODO, to be written by hand.

Patterns that need a custom spec. The template says that the message, cause and "initCause still allowed" are just what
super(...) was given. That is wrong or too weak in these cases. --jml does 7 and the simple cases of 1, and reports the
others as hand work.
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
7. Superclass that is itself one of these: the spec must follow the superclass's constructor spec (--jml does that).
   E.g. java.rmi.NoSuchObjectException(s) extends RemoteException, which has already set the cause.
8. getCause() returns a field of the class, but the constructors leave Throwable's cause unset and initCause() is not
   overridden: then initCause() succeeds without changing getCause(). Use standardThrowableOwnCause, which says nothing
   about initCause. E.g. javax.management.MBeanException.
Methods that cannot be verified against the JDK code get a FIXME comment with the reason in the .jml, and an --exclude in
options-verify. In --exclude, an item is also a regular expression on the method's name, in which () matches nothing: so
X.X() excludes every constructor of X, not only the one without parameters (#1536).
The client test of a custom spec is also partly by hand: check each getter, null arguments, and for 3 that an
assignment to the field loses the old message (test/gitbug1244).
"""

import os
import re
import sys

sys.dont_write_bytecode = True  # no __pycache__ in tools
import jml_wrong

# A non-null argument (Java text, used in main only) for a parameter of the given simple type; null for other types
VALUES = {'String': '"m"', 'Throwable': 'new RuntimeException("c")', 'Exception': 'new Exception("c")', 'Error': 'new Error("c")',
          'RuntimeException': 'new RuntimeException("c")', 'IOException': 'new java.io.IOException("c")', 'Object': '"object"',
          'int': '5', 'short': '(short) 5', 'long': '5L', 'boolean': 'true', 'char': "'x'", 'float': '1.5f', 'double': '1.5',
          'int[]': 'new int[]{ 1, 2 }', 'long[]': 'new long[]{ 1L, 2L }', 'boolean[]': 'new boolean[]{ true }',
          'Callback': 'new javax.security.auth.callback.NameCallback("p")',
          'DataFlavor': 'java.awt.datatransfer.DataFlavor.stringFlavor',
          'PropertyChangeEvent': 'new java.beans.PropertyChangeEvent("s", "p", "a", "b")',
          'TreeExpansionEvent': 'new javax.swing.event.TreeExpansionEvent("s", new javax.swing.tree.TreePath("p"))',
          'Locator': 'new org.xml.sax.helpers.LocatorImpl()', 'ValueExp': 'javax.management.Query.value("v")',
          'Method': 'Object.class.getMethods()[0]',
          'Location': 'new javax.xml.stream.Location() { public int getLineNumber() { return 1; } public int getColumnNumber() { return 2; }'
                      ' public int getCharacterOffset() { return 3; } public String getPublicId() { return "p"; } public String getSystemId() { return "s"; } }',
          'URIReference': 'new javax.xml.crypto.URIReference() { public String getURI() { return "u"; } public String getType() { return "t"; } }',
          'List': 'new java.util.ArrayList<>()',
          'Map': 'new java.util.HashMap<>()', 'Hashtable': 'new java.util.Hashtable<>()', 'Class': 'Override.class'}
PRIMITIVE = {'int', 'short', 'long', 'boolean', 'char', 'float', 'double', 'byte'}


def strip_comments(s):
    return re.sub(r'/\*@?|@?\*/', ' ', s)


def parse_jml(path, cls, full=False):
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
            params = parse_params(re.sub(r'\b(final|nullable|non_null)\b', ' ', cm.group(2)))
            if not full:
                params = [(simple(t), n) for t, n in params]
            ctors.append((cm.group(1), params, spec))
        else:
            mm = re.match(r'\s*(public|protected)\s+[\w<>\[\]?,.\s]*?\b(\w+)\s*\(', code)
            if mm and mm.group(2) != cls:
                methods.append(s)
        if s:
            spec = []
    return abstract, sup, ctors, methods


def clauses(spec):
    """(keyword, expression) of the clauses of a specification case; lines of a multi-line clause are joined"""
    text = ' '.join(re.sub(r'^\s*(//(?:[-+]RAC)?@)', '', ln).split(' //')[0].strip() for ln in spec if '@' in ln.split('//')[-1][:6] or '@' in ln[:12])
    return [(k, ' '.join(e.split())) for k, e in re.findall(r'\b(ensures|recommends|requires|signals_only|signals)\s+([^;]*);', text)]


def conjuncts(ex):
    """The operands of the top-level & and && of ex, which is one conjunct if it has a top-level ?"""
    out, depth, cur = [], 0, ''
    for tok in re.findall(r'"(?:[^"\\]|\\.)*"| &&? |.', ex):
        if tok in '([{':
            depth += 1
        elif tok in ')]}':
            depth -= 1
        elif tok == '?' and depth == 0:
            return [ex]
        if tok in (' & ', ' && ') and depth == 0:
            out.append(cur)
            cur = ''
        else:
            cur += tok
    return out + [cur]


def message_check(x, params):
    """The check that msg0 has the characters of the String expression x"""
    if x in ('null', '(String) null'):
        return 'msg0 == null'
    if x.startswith('"'):
        return f'msg0 != null && msg0.equals({x})'
    return f'({x} == null ? msg0 == null : {x}.equals(msg0))'


def checks(spec, params, getters, fields, todo):
    """[(check, True if it is not for RAC)] implied by the specification of a constructor for the object 'obj', whose
    getMessage() is 'msg0'; the last ones are about the result of initCause ('thrown'). Unknown clauses are added to todo"""
    out, late = [], []
    types = dict((n, simple(t)) for t, n in params)

    def add(cond, x, norac=False):
        out.append(((cond + ' ==> ' if cond else '') + (f'({x})' if cond and ('?' in x or '&&' in x) else x), norac))

    def cause(cond, c, isset):
        c = 'null' if c in ('(Throwable) null', '(Exception) null') else c
        add(cond, f'obj.getCause() == {c}')
        if isset is not None:
            late.append((cond, f'(thrown && obj.getCause() == {c})' if isset else '(!thrown && obj.getCause() == c2)'))

    for kw, ex in clauses(spec):
        if kw != 'ensures':
            continue
        m = re.fullmatch(r'(.*?) ==> (.*)', ex)
        cond, ex = (m.group(1), m.group(2)) if m else ('', ex)
        if ' | ' in cond:
            cond = f'({cond})'
        for c in conjuncts(ex):
            m = re.fullmatch(r'(standardThrowable\w*)\((.*)\)', c)
            if m:
                kind, args = m.group(1), split_args(m.group(2))
                if kind == 'standardThrowableOwnCause':
                    cause(cond, args[0], None)
                    if '_cause' in getters:
                        add(cond, f'obj.{getters["_cause"]}() == {args[0]}')
                elif kind == 'standardThrowableUnspecifiedMessage':
                    cause(cond, args[0] if args else 'null', bool(args))
                elif not args:
                    add(cond, 'msg0 == null')
                    cause(cond, 'null', False)
                elif len(args) == 1 and arg_type(args[0], types) not in ('String', None):
                    add(cond, f'({args[0]} == null) == (msg0 == null)' if args[0] in types else 'msg0 == null')
                    cause(cond, args[0], True)
                else:
                    add(cond, message_check(args[0], params))
                    cause(cond, args[1] if len(args) > 1 else 'null', len(args) > 1)
                continue
            m = re.fullmatch(r'messageIs\((.*)\)', c)
            if m:
                add(cond, message_check(m.group(1), params))
                continue
            m = re.fullmatch(r'initMessage\((.*)\)', c)
            if m:
                add(cond, f'({m.group(1)} == null) == (msg0 == null)')
                continue
            if c == '_hasMessage':
                add(cond, 'msg0 != null')
                continue
            m = re.fullmatch(r'_hasMessage == (.*)', c)
            if m:
                add(cond, f'(msg0 != null) == {m.group(1)}')
                continue
            if c.startswith('detailMessage == '):
                continue
            m = re.fullmatch(r'(?:this\.)?(\w+)(\(\))? (==) ([^?]*|\(.*\))', c)
            if m:
                f = m.group(1)
                if m.group(2):
                    add(cond, f'obj.{f}() == {m.group(4)}')
                elif f in getters:
                    add(cond, f'obj.{getters[f]}() == {m.group(4)}')
                elif f in fields:
                    add(cond, f'obj.{f} == {m.group(4)}', 'public' not in fields[f])
                else:
                    todo.append('ensures ' + c)
                continue
            m = re.fullmatch(r'String\.equals\((\w+\(\)), (.*)\)', c)
            if m:
                add(cond, f'({m.group(2)}).equals(obj.{m.group(1)})')
                continue
            todo.append('ensures ' + c)
    # the specifications of a constructor can repeat a check
    out = [x for i, x in enumerate(out) if x not in out[:i]]
    return out, [f'({c} ==> {v})' if c else v[1:-1] if len(late) == 1 else v for c, v in late]


def label(params):
    return '_'.join(simple(t).replace('[]', 'Array') for t, n in params) or 'noargs'


def generate(specs, tdir, fq, force):
    pkg, cls = fq.rsplit('.', 1)
    path = os.path.join(specs, pkg.replace('.', '/'), cls + '.jml')
    text = open(path).read()
    abstract, sup, ctors, methods = parse_jml(path, cls, True)
    getters = dict(x for x in re.findall(r'ensures\s+\\result == (?:this\.)?(\w+);\s*\n(?:\s*//@ spec_pure[^\n]*\n|(?=\s*public /\*@ spec_pure))\s*public [^;\n]*?\b(\w+)\s*\(\s*\);', text) if x[1] != 'getCause')
    own = re.search(r'represents _cause = (\w+);', text)
    if own and own.group(1) in getters:
        getters['_cause'] = getters[own.group(1)]
    fields = dict((n, m) for m, n in re.findall(r'^    ((?:public |protected |private |final |transient |volatile )*)[\w.]+(?:<[^;=()]*>)?(?:\[\])* (\w+);', text, re.M))
    constants = re.findall(r'^    public static final \w+ (\w+)', text, re.M)
    todo, calls, bodies, subctors, novalue = [], [], [], [], set()
    const = None
    for access, params, spec in ctors:
        cl = clauses(spec)
        nonnull = {}
        special = [e for k, e in cl if k in ('recommends', 'requires')]
        for r in special:
            m = re.fullmatch(r'((?:\w+ != null(?: && )?)+) else (\w+)', r)
            if m:
                nonnull.update((n, m.group(2)) for n in re.findall(r'(\w+) != null', m.group(1)))
        name = 'construct_' + label(params)
        sig = cls + '(' + ', '.join(t + ' ' + n for t, n in params) + ')'
        cs, late = checks(spec, params, getters, fields, todo)
        if [r for r in special if not re.fullmatch(r'((?:\w+ != null(?: && )?)+) else (\w+)', r)] or not cs:
            todo.append('constructor ' + sig)
            continue

        def ref(t):
            return not (t in PRIMITIVE)
        ps = ', '.join(('' if not ref(t) or n in nonnull else '/*@ nullable */ ' if '[' not in t else '') + (t if '[' not in t or n in nonnull else t.replace('[]', ' /*@ nullable */ []')) + ' ' + n for t, n in params)
        args = ', '.join(n for t, n in params)
        sub = abstract or access == 'protected'
        ind = '            ' if sub else '        '
        e = 'this' if sub else 'obj'
        body = []
        if any('msg0' in c for c, r in cs):
            body.append(f'{ind}/*@ nullable */ String msg0 = {e}.getMessage();\n')
        for c, norac in cs:
            if constants:
                c = re.sub(r'(?<![\w.])(' + '|'.join(constants) + r')\b', cls + r'.\1', c)
            body.append(f'{ind}//{"-RAC" if norac else ""}@ check {c.replace("obj.", e + ".") if sub else c};\n')
        if late:
            body.append(f'{ind}Throwable c2 = new Error();\n{ind}boolean thrown = false;\n{ind}try {{ {e}.initCause(c2); }} catch (IllegalStateException x) {{ thrown = true; }}\n')
            body.append(f'{ind}//@ check {" && ".join(late).replace("obj.", e + ".")};\n')
        if sub:
            subctors.append(f'        Sub({ps}) {{\n            super({args});\n' + ''.join(body) + '        }\n')
        else:
            bodies.append(f'    public static void {name}({ps}) {{\n        {cls} obj = new {cls}({args});\n' + ''.join(body) + '    }\n')
        vals = []
        for t, n in params:
            v = VALUES.get(simple(t))
            if v is None:
                novalue.add(t)
                v = 'null'
            vals.append(v)
        target = 'new Sub' if sub else name
        sets = [vals]
        for i, (t, n) in enumerate(params):
            if ref(t) and n not in nonnull and vals[i] != 'null':
                sets.append(vals[:i] + [f'({t}) null' if sub else 'null'] + vals[i + 1:])
        calls += [f'{target}({", ".join(v)});' for v in sets]
        if nonnull:
            nb = [f'        boolean thrown = false;\n']
            for i, (t, n) in enumerate(params):
                if n in nonnull:
                    a = ', '.join(f'({t}) null' if j == i else m for j, (u, m) in enumerate(params))
                    nb.append(f'        thrown = false;\n        try {{ new {cls}({a}); }} catch ({nonnull[n]} x) {{ thrown = true; }}\n        //@ check thrown;\n')
            nb[1] = nb[1].replace('        thrown = false;\n', '', 1)
            bodies.append(f'    public static void null_{label(params)}({ps}) {{\n' + ''.join(nb) + '    }\n')
            calls.append(f'null_{label(params)}({", ".join(vals)});')
        if const is None and not sub:
            m = next((re.fullmatch(r'(?:standardThrowable|messageIs)\((\w+)(?:, .*)?\)', x) for k, x in cl if k == 'ensures' and re.fullmatch(r'(?:standardThrowable|messageIs)\((\w+)(?:, .*)?\)', x)), None)
            if m and dict((n, simple(t)) for t, n in params).get(m.group(1)) == 'String' and not nonnull:
                const = (', '.join('"abc"' if n == m.group(1) else f'({t}) null' if ref(t) else VALUES[simple(t)] for t, n in params))
    if const:
        bodies.append(f'    public static void constant() {{\n        {sup} obj = new {cls}({const});\n        /*@ nullable */ String msg0 = obj.getMessage();\n'
                      '        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;\n    }\n')
        calls.append('constant();')
    covered = set(getters.values()) | {'getMessage', 'getCause', 'toString', 'printStackTrace', 'initCause'}
    for m in methods:
        if re.search(r'(\w+)\s*\(', strip_comments(m)).group(1) not in covered:
            todo.append('method ' + m)
    if not ctors:
        todo.append('no public or protected constructors')
    for t in sorted(novalue):
        todo.append('main uses null for ' + t)
    imports = sorted(set(re.findall(r'^import\s+[\w.*]+;', text, re.M)) | ({f'import {pkg}.*;'} if pkg != 'java.lang' else set()))
    src = ('\n'.join(imports) + '\n\n' if imports else '') + f'public class Test{cls} {{\n\n' \
        + '    @org.jmlspecs.annotation.SkipEsc\n    public static void main(String... args) {\n' \
        + ''.join(f'        {c}\n' for c in calls) + '        System.out.println("DONE");\n    }\n\n' \
        + (f'    static class Sub extends {cls} {{\n\n' + '\n'.join(subctors) + '    }\n' + ('\n' if bodies else '') if subctors else '') \
        + '\n'.join(bodies) + '}\n'
    # the existing class folder, in whichever group holds it, else a new one in group 'exception'
    name = fq.replace('.', '-')
    d = next((os.path.join(tdir, g, name) for g in sorted(os.listdir(tdir))
              if os.path.isdir(os.path.join(tdir, g, name))), os.path.join(tdir, 'exception', name))
    f = os.path.join(d, f'Test{cls}.java')
    if os.path.exists(f) and not force:
        print(f'{fq}: exists, skipped')
        return
    os.makedirs(d, exist_ok=True)
    open(f, 'w').write(src)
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


OBJ = {'String', 'Throwable'}


def simple(t):
    return re.sub(r'<.*', '', t).split('.')[-1]


def split_args(text):
    """The comma-separated parts of text, not splitting within brackets or string literals"""
    out, depth, cur = [], 0, ''
    for tok in re.findall(r'"(?:[^"\\]|\\.)*"|.', text, re.S):
        if tok in '([{<':
            depth += 1
        elif tok in ')]}>':
            depth -= 1
        if tok == ',' and depth == 0:
            out.append(cur.strip())
            cur = ''
        else:
            cur += tok
    return out + ([cur.strip()] if cur.strip() else [])


def final_params(text):
    """The names of the parameters declared final; a .jml must repeat that modifier"""
    return {re.search(r'(\w+)[\s\[\]]*$', p).group(1) for p in split_args(text) if re.search(r'\bfinal\b', p)}


def parse_params(text):
    """[(type, name)] of a parameter list; the type keeps its package and type arguments"""
    out = []
    for prm in split_args(text):
        prm = re.sub(r'@\w+(\([^)]*\))?|/\*@.*?\*/|\bfinal\b', ' ', prm)
        m = re.fullmatch(r'\s*(.*?[\s\]>])\s*(\w+)((?:\[\])*)\s*', prm, re.S)
        out.append((' '.join((m.group(1).strip() + m.group(3)).split()), m.group(2)))
    return out


def arg_type(a, types):
    """The simple type of an argument expression; '' is any reference type; None if it is not a simple argument"""
    cast = re.fullmatch(r'\(\s*([\w.]+)\s*\)\s*null', a)
    if a in types:
        return simple(types[a])
    if cast:
        return simple(cast.group(1))
    if a == 'null':
        return ''
    if a in ('true', 'false'):
        return 'boolean'
    if re.fullmatch(r'-?\d+', a):
        return 'int'
    if re.fullmatch(r'"(?:[^"\\]|\\.)*"', a):
        return 'String'
    return None


def same_type(arg, param):
    return arg == param or (arg == '' and param[0].isupper()) or (param == 'Throwable' and re.search(r'(Exception|Error)$', arg or ''))


def substitute(line, env):
    """The spec line with the parameters replaced by the arguments; not a field after 'this.'"""
    def rep(m):
        a = env.get(m.group(0))
        return m.group(0) if a is None else a[0] if a[0] != 'null' or a[1] not in OBJ else f'({a[1]}) null'
    return re.sub(r'(?<![\w.])\w+(?!\w|\()', rep, line)


def delegated(ctors, args, types):
    """The postconditions of the constructor, among ctors [(params, ensures)], that is called with args"""
    ats = [arg_type(a, types) for a in args]
    if None in ats:
        return None
    for exact in (True, False):
        for params, ens in ctors:
            pts = [simple(t) for t, n in params]
            if len(pts) == len(ats) and all(x == y if exact else same_type(x, y) for x, y in zip(ats, pts)):
                env = {n: (a, simple(t)) for (t, n), a in zip(params, args)}
                return [substitute(e, env) for e in ens]
    return None


def super_ctors(specs, sup):
    """[(params, ensures)] of the constructors in the superclass's .jml. A private field in a postcondition is replaced
    by the getter whose specification is that it returns the field"""
    path = os.path.join(specs, sup.replace('.', '/') + '.jml')
    if not os.path.exists(path):
        return None
    text = open(path).read()
    getters = dict((f, g) for f, g in re.findall(
        r'ensures\s+\\result == (?:this\.)?(\w+);\s*\n(?:\s*//@[^\n]*\n)*\s*public [^;\n]*?\b(\w+)\s*\(\s*\);', text))
    out = []
    for access, params, spec in parse_jml(path, sup.rsplit('.', 1)[1], True)[2]:
        ens = []
        for ln in spec:
            t = ln.strip()
            if re.match(r'//(-RAC)?@\s*(ensures|recommends)\b', t) and '\\typeof(this)' not in t:
                ens.append(re.sub(r'\bthis\.(\w+)', lambda m: getters[m.group(1)] + '()' if m.group(1) in getters else m.group(0), t))
        out.append((params, ens))
    return out


def jml_for(jdk, specs, fq):
    """The .jml text for class fq, or (None, reason) if it needs hand work."""
    pkg, cls = fq.rsplit('.', 1)
    path = os.path.join(jdk, fq.replace('.', '/') + '.java')
    if not os.path.exists(path):
        return None, 'no source in ' + jdk
    src = strip_java_comments(open(path).read())
    m = re.search(r'^((?:@\w+(?:\([^)]*\))?\s*)*)public\s+((?:[\w-]+\s+)*?)class\s+' + cls
                  + r'\s+extends\s+([\w.]+)\s*(implements\s+[\w\s,.<>]+?)?\s*(permits\s+[\w\s,.]+)?\{', src, re.M)
    if not m:
        return None, 'class declaration not recognized'
    if '@Deprecated' in m.group(1):
        return None, 'deprecated'
    mods, sup, permits = m.group(2).split(), m.group(3), m.group(5)
    if m.group(4):
        return None, 'implements an interface'
    supfq = sup
    if '.' not in sup:
        im = re.search(r'^import\s+([\w.]+\.' + sup + r')\s*;', src, re.M)
        if im:
            supfq = im.group(1)
        else:
            star = [p for p in [pkg, 'java.lang'] + re.findall(r'^import\s+([\w.]+)\.\*;', src, re.M)
                    if os.path.exists(os.path.join(specs, p.replace('.', '/'), sup + '.jml'))]
            supfq = (star or [pkg])[0] + '.' + sup
        if supfq.rsplit('.', 1)[0] not in (pkg, 'java.lang'):
            sup = supfq
    supers = super_ctors(specs, supfq)
    if supers is None:
        return None, 'the superclass has no .jml: ' + supfq
    body = src[m.end():]
    finals = {}   # params -> the names of the final ones
    ctors, getters, reasons = [], [], []   # ctors: (access, params, ensures)
    pending = []
    i = 0
    while True:
        cm = re.search(r'(?:^|\n)\s*(?:@\w+(?:\([^)]*\))?\s*)*(public\s+|protected\s+|private\s+|)((?:[\w<>\[\],.?]+\s+)*?)(\w+)\s*\(([^)]*)\)\s*(?:throws[^{;]*)?\{', body[i:])
        if not cm:
            break
        start = i + cm.end() - 1
        end = body_end(body, start)
        block = body[start + 1:end - 1].strip()
        i = end
        access, rtype, name = cm.group(1).strip(), cm.group(2).strip(), cm.group(3)
        if access == 'private' or not access:
            continue
        if name != cls:
            g = re.fullmatch(r'return\s+(?:this\s*\.\s*)?(\w+)\s*;', block)
            if g and not cm.group(4).strip() and rtype.split()[0] != 'static':
                getters.append((access, rtype, name, g.group(1)))
            else:
                reasons.append('method ' + name)
            continue
        params = parse_params(cm.group(4))
        types = dict((n, t) for t, n in params)
        finals[tuple(params)] = final_params(cm.group(4))
        stmts = [x.strip() for x in block.split(';') if x.strip()]
        call = re.fullmatch(r'(super|this)\s*\((.*)\)', stmts[0], re.S) if stmts else None
        args = split_args(call.group(2)) if call else []
        label = f'constructor {cls}({", ".join(simple(t) for t, n in params)})'
        sets = []
        for st in stmts[1 if call else 0:]:
            a = re.fullmatch(r'(?:this\s*\.\s*)?(\w+)\s*=\s*(\S+)', st)
            if not a or arg_type(a.group(2), types) is None:
                reasons.append(f'{label} statement: {" ".join(st.split())[:60]}')
                break
            sets.append((a.group(1), a.group(2)))
        else:
            pending.append((access, params, types, call.group(1) if call else 'super', args, sets, label))
    done = {}
    while pending:
        rest = []
        for p in pending:
            access, params, types, which, args, sets, label = p
            known = supers if which == 'super' else [(ps, es) for a, ps, es in done.values()]
            ens = delegated(known, args, types)
            if ens is None and which == 'super' and len(args) == 1 and re.search(r'"\s*\+|\+\s*"', args[0]):
                # a computed message; the superclass must have the constructor for a String
                ens = delegated(supers, ['"x"'], types)
                if ens == ['//-RAC@   ensures standardThrowable("x");']:
                    ens = ['//-RAC@   ensures standardThrowableUnspecifiedMessage();', '//-RAC@   ensures _hasMessage;']
                else:
                    ens = None
            if ens is None:
                rest.append(p)
                continue
            done[label] = (access, params, ens + [f'//-RAC@   ensures this.{f} == {v};' for f, v in sets])
        if len(rest) == len(pending):
            reasons += [f'{p[6]} {p[3]} args {" ".join(str(p[4]).split())[:90]}' for p in rest]
            break
        pending = rest
    ctors = list(done.values())
    fields = {}
    constants = []
    depth0 = re.sub(r'\{[^{}]*\}', '{}', re.sub(r'\{[^{}]*\}', '{}', re.sub(r'\{[^{}]*\}', '{}', body)))
    for fm in re.finditer(r'^[ \t]*((?:(?:public|protected|private|static|final|transient|volatile)\s+)*)([\w.]+(?:<[^=;(){}]*>)?(?:\[\])*)\s+(\w+)\s*(=[^;]*)?;', depth0, re.M):
        fmods, t, n, init = fm.group(1).split(), fm.group(2), fm.group(3), fm.group(4)
        if n in ('serialVersionUID', 'serialPersistentFields') or t in ('return', 'throw'):
            continue
        if 'static' in fmods:
            if 'private' not in fmods and 'final' in fmods and init:
                constants.append(f'    {" ".join(fmods)} {t} {n} {" ".join(init.split())};')
            elif 'private' not in fmods:
                reasons.append('static field ' + n)
        else:
            if init and init.split() != ['=', 'null']:
                reasons.append('initialized field ' + n)
            fields[n] = (fmods, t)
    used = {g[3] for g in getters} | {f for c in ctors for f in re.findall(r'this\.(\w+) ==', ' '.join(c[2]))}
    for f in used - set(fields):
        reasons.append('unknown field ' + f)
    for access, rtype, name, f in getters:
        if name in ('getMessage', 'getLocalizedMessage', 'toString', 'getCause'):
            reasons.append('method ' + name)
    for f, (fmods, t) in fields.items():
        for a, params, ens in ctors:
            if f in used and not any(f'this.{f} ==' in e for e in ens):
                reasons.append(f'field {f} not set by constructor({", ".join(simple(t) for t, n in params)})')
    if reasons:
        return None, '; '.join(reasons)
    imports = [x for x in re.findall(r'^import\s+[\w.*]+;', src, re.M)
               if re.search(r'\b' + x[:-1].split('.')[-1].replace('*', 'NONE') + r'\b',
                            ' '.join([t for f in fields.values() for t in f[1:]] + [t for c in ctors for t, n in c[1]] + [g[1] for g in getters]))]
    out = [f'package {pkg};', ''] + (sorted(set(imports)) + [''] if imports else []) + ['//@ nullable_by_default']
    head = ' '.join(['public'] + mods + ['class', cls, 'extends', sup])
    if permits:
        names = [n.strip() for n in permits.split(None, 1)[1].split(',')]
        head += '\n    permits ' + (',\n            '.join(names))
    out.append(head + ' {')
    if constants:
        out += [''] + constants
    shown = [(n, f) for n, f in fields.items() if n in used or 'public' in f[0] or 'protected' in f[0]]
    if shown:
        out.append('')
    for n, (fmods, t) in shown:
        if 'public' not in fmods:
            out.append('    //@ spec_public')
        out.append(f'    {" ".join(fmods + [t])} {n};')
    for access, params, ens in ctors:
        out += ['', f'    //@ {access} normal_behavior'] + ['    ' + e for e in ens]
        out += ['    //@ pure', f'    {access} {cls}({", ".join(("final " if n in finals[tuple(params)] else "") + t + " " + n for t, n in params)});']
    for access, rtype, name, f in getters:
        out += ['', f'    //@ {access} normal_behavior', f'    //-RAC@   ensures \\result == {f};', '    //@ spec_pure helper',
                f'    {access} {rtype} {name}();']
    out.append('}')
    return '\n'.join(out) + '\n', None


def main(argv):
    if argv and argv[0] == '--jml':
        jdk, specs = argv[1], argv[2]
        for fq in argv[3:]:
            text, reason = jml_for(jdk, specs, fq)
            if text is None:
                print(f'{fq}: by hand: {reason}')
                continue
            path = os.path.join(specs, fq.replace('.', '/') + '.jml')
            os.makedirs(os.path.dirname(path), exist_ok=True)
            open(path, 'w').write(text)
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
