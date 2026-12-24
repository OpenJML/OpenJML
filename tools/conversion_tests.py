#!/usr/bin/env python3
"""Generates the #1298 conversion tests in OpenJMLTest/test (gitbug1298assign, gitbug1298args, gitbug1298casts,
gitbug1298ops, gitbug1298compound) and checks OpenJML's diagnostics against the truth: javac's own diagnostics for
cells with only Java types (not BigInteger or BigDecimal), and the JML rules below for the others.

usage: conversion_tests.py write <testdir-root>    writes the test sources (e.g. OpenJMLTest/test)
       conversion_tests.py java <outdir>           writes the Java-only analogs; compile each directory with
                                                   javac -XDrawDiagnostics -Xmaxerrs 100000 *.java > diags 2>&1
       conversion_tests.py check <jmldir> <javadir>
                                                   compares <jmldir>/<test>/diags (openjml --check -XDrawDiagnostics
                                                   -Xmaxerrs 100000 on the test sources) with the truth
"""
import re, sys, os

V = {'byte':'b','char':'ch','int':'i','long':'l','float':'f','double':'d','Integer':'I','Double':'D',
     '\\bigint':'g','\\real':'r','BigInteger':'B','BigDecimal':'E','Object':'o','boolean':'c'}
CONV = ['byte','char','int','long','float','double','Integer','Double','\\bigint','\\real','BigInteger','BigDecimal','Object','boolean']
OPS = ['int','long','double','Integer','Double','\\bigint','\\real','BigInteger','BigDecimal','boolean','Object']
JAVA = {'byte','char','int','long','float','double','Integer','Double','Object','boolean'}
PRIMNUM = ['byte','char','int','long','float','double']
INTEGRAL = {'byte','char','short','int','long','\\bigint'}
NUM = set(PRIMNUM) | {'\\bigint','\\real'}
REF = {'Integer','Double','BigInteger','BigDecimal','Object'}
UNBOX = {'Integer':'int','Double':'double','BigInteger':'\\bigint','BigDecimal':'\\real'}
BOX = {'int':'Integer','double':'Double','\\bigint':'BigInteger','boolean':'Boolean','byte':'Byte','char':'Character',
       'long':'Long','float':'Float'}
JWIDEN = {('byte','int'),('byte','long'),('byte','float'),('byte','double'),('char','int'),('char','long'),
          ('char','float'),('char','double'),('int','long'),('int','float'),('int','double'),('long','float'),
          ('long','double'),('float','double')}

def U(t): return UNBOX.get(t, t)
def widen(a, b):
    if (a, b) in JWIDEN: return True
    if b == '\\bigint': return a in INTEGRAL and a != '\\bigint'
    if b == '\\real': return a in NUM and a != '\\real'
    return False
def refsub(a, b): return a == b or b == 'Object'
def assign(s, t):
    if s == t or widen(s, t): return True
    if s in REF and t in REF: return refsub(s, t)
    if s in BOX and refsub(BOX[s], t) and BOX[s] in REF | {'Boolean','Byte','Character','Long','Float'}: return True
    u = U(s)
    return u != s and (u == t or widen(u, t))
def cast(s, t):
    if assign(s, t): return True
    if s in NUM and t in NUM: return True
    if s in REF and t in REF and refsub(t, s): return True
    if s == 'Object' and (t in BOX or t == '\\real'): return True   # narrowing reference conversion, then unboxing (to \\real from BigDecimal)
    return False
def bp(a, b):
    if '\\real' in (a, b): return '\\real'
    if 'double' in (a, b) or 'float' in (a, b):
        if '\\bigint' in (a, b): return '\\real'
        return 'double' if 'double' in (a, b) else 'float'
    if '\\bigint' in (a, b): return '\\bigint'
    if 'long' in (a, b): return 'long'
    return 'int'
def unary(a): return 'int' if a in ('byte','char','short') else a
def binop(op, x, y):
    """the result type of x op y, or None if it is an error"""
    ux, uy = U(x), U(y)
    if op == '+' or op == '<':
        if ux in NUM and uy in NUM: return bp(ux, uy) if op == '+' else 'boolean'
        return None
    if op == '&':
        if ux in INTEGRAL and uy in INTEGRAL: return bp(ux, uy)
        if ux == 'boolean' and uy == 'boolean': return 'boolean'
        return None
    if op == '<<':
        if ux in INTEGRAL and uy in INTEGRAL: return unary(ux)
        return None
    if op == '==':
        if ux in NUM and uy in NUM and not (x in REF and y in REF): return 'boolean'
        if ux == 'boolean' and uy == 'boolean': return 'boolean'
        if x in REF and y in REF: return 'boolean' if cast(x, y) or cast(y, x) else None
        return None  # a primitive and a reference that does not unbox to a numeric type, e.g. 1 == o (javac too)
    if op == '?:':
        if x == y: return x
        if ux in NUM and uy in NUM: return bp(unary(ux), unary(uy)) if ux != uy else ux
        if ux == 'boolean' and uy == 'boolean': return 'boolean'
        if (x in REF or x in BOX) and (y in REF or y in BOX): return 'Object'
        return None
    raise Exception(op)
def compound(op, t, s):
    r = binop(op, t, s)
    return r is not None and cast(r, t)
def arr(t):
    if t in REF or t not in V: return 'Object[]'
    return t + '[]'

HEAD = "import java.math.*;\n\n"

def assemble(body, nl):
    # body[0] is the class line, body[1:1+nl] the header comment, which goes before it
    return HEAD + '\n'.join(body[1:1+nl]) + '\n' + body[0] + '\n'.join(body[1+nl:]) + '\n}\n'

def tyfuns(java):
    ts = ['int','long','float','double','boolean'] + ([] if java else ['\\bigint','\\real'])
    fs = ["    %sstatic %s[] ty(%s x) { return null; }" % ('' if java else '//@ model pure ', t, t) for t in ts]
    fs.append("    %sstatic Object[] ty(Object x) { return null; }" % ('' if java else '//@ model pure '))
    return fs

def params(types, java):
    return ', '.join('%s %s' % (t, V[t]) for t in types if not java or t in JAVA)

def model(java):
    return '' if java else '//@ model '

# Each generator returns (lines, cells) where cells are (lineindex, start, end, truth, javaOnly, label)
def method_line(java, name, types, body_cells, comment=''):
    pre = "    %sstatic void %s(%s) { " % (model(java), name, params(types, java))
    line = pre
    cells = []
    for text, truth, jonly, label in body_cells:
        start = len(line)
        line += text + ' '
        cells.append((start, len(line), truth, jonly, label))
    line += '}'
    if comment: line += ' // ' + comment
    return line, cells

def conv_matrix(java, kind):
    lines, cells = [], []
    for s in CONV:
        body = []
        for t in CONV:
            jonly = s in JAVA and t in JAVA
            if java and not jonly: continue
            v = V[t] + '1'
            if kind == 'assign': text, truth = '%s %s = %s;' % (t, v, V[s]), assign(s, t)
            elif kind == 'cast': text, truth = '%s %s = (%s)%s;' % (t, v, t, V[s]), cast(s, t)
            else: text, truth = 'a_%s(%s);' % (V[t], V[s]), assign(s, t)
            body.append((text, truth, jonly, '%s->%s' % (s, t)))
        if not body: continue
        ok = [t for t in CONV if (assign(s, t) if kind != 'cast' else cast(s, t))]
        name = ('from_' if kind != 'cast' else 'cast_') + s.replace('\\', '')
        line, cs = method_line(java, name, [s], body, 'OK: ' + ' '.join(ok))
        lines.append(line); cells.append(cs)
    return lines, cells

def write_file(path, header, lines):
    with open(path, 'w') as f: f.write(header + '\n'.join(lines) + '\n}\n')

def gen(java):
    """returns {dir: (filename, text, [(lineno, cells)])}"""
    out = {}
    cls = lambda n: "public class %s {\n" % n
    # assignment
    L, C = [], []
    L.append("// Assignment conversions (#1298), as in javac: each line assigns x to each type; its comment lists the")
    L.append("// target types that are allowed, and every other assignment is an error. The last lines check constants,")
    L.append("// which (only in assignments) may narrow to byte, short or char, and arrays, which are invariant.")
    hdr = len(L)
    ls, cs = conv_matrix(java, 'assign')
    body = [cls('Assign')] + L
    base = len(HEAD.split('\n')) - 1 + len(body)
    rows = []
    for k, (l, c) in enumerate(zip(ls, cs)): rows.append((base + k + 1, c))
    body += ls
    const = [('byte b1 = 5;', True, True, 'c1'), ('short s1 = 5;', True, True, 'c2'), ('char ch1 = 5;', True, True, 'c3'),
             ('Byte b2 = 5;', True, True, 'c4'), ('Character ch2 = 5;', True, True, 'c5'), ('byte b3 = 500;', False, True, 'c6'),
             ('Long l1 = 5;', False, True, 'c7'), ('int i1 = 5L;', False, True, 'c8'), ('\\bigint g1 = 5;', True, False, 'c9'),
             ('\\real r1 = 2.5;', True, False, 'c10'), ('\\bigint g2 = 2.5;', False, False, 'c11'),
             ('BigInteger B1 = 5;', False, False, 'c12'), ('BigDecimal E1 = 2.5;', False, False, 'c13')]
    const = [x for x in const if not java or x[2]]
    line, c = method_line(java, 'constants', [], const, 'errors: 500 to byte, 5 to Long, 5L to int, 2.5 to \\bigint, 5 to BigInteger, 2.5 to BigDecimal')
    body.append(line); rows.append((base + len(ls) + 1, c))
    if not java:
        arrs = [('\\bigint[] a1 = new \\bigint[1];', True, False, 'a1'), ('\\real[] a2 = new \\bigint[1];', False, False, 'a2'),
                ('long[] a3 = new int[1];', False, False, 'a3'), ('Object a4 = new \\bigint[1];', True, False, 'a4')]
        line, c = method_line(java, 'arrays', [], arrs, 'errors: \\bigint[] to \\real[], int[] to long[]')
        body.append(line); rows.append((base + len(ls) + 2, c))
        nulls = [('\\bigint n1 = null;', False, False, 'n1'), ('\\real n2 = null;', False, False, 'n2'),
                 ('BigInteger n3 = null;', True, False, 'n3'), ('int n4 = null;', False, False, 'n4')]
        line, c = method_line(java, 'nulls', [], nulls, 'errors: null to \\bigint, \\real, int')
        body.append(line); rows.append((base + len(ls) + 3, c))
    out['gitbug1298assign'] = ('Assign.java', assemble(body, 3), rows)

    # arguments
    L = ["// Method argument conversions (#1298), as in javac's loose invocation context: each line passes x to a",
         "// method of each parameter type; its comment lists the parameter types that are allowed. Unlike an",
         "// assignment, a constant argument does not narrow. The overload lines show that a widening (strict phase)",
         "// is chosen before boxing or unboxing, and that the most specific applicable method is chosen; the result",
         "// type shows which method is called."]
    funs = []
    for t in CONV + ['short']:
        if java and t not in JAVA | {'short'}: continue
        funs.append("    %sstatic boolean a_%s(%s x) { return true; }" % ('' if java else '//@ model pure ', V.get(t, 's'), t))
    over = ["    %sstatic int[] p1(Integer x) { return null; }" % ('' if java else '//@ model pure '),
            "    %sstatic long[] p1(long x) { return null; }" % ('' if java else '//@ model pure ')]
    if not java:
        over += ["    //@ model pure static int[] p2(Integer x) { return null; }",
                 "    //@ model pure static \\bigint[] p2(\\bigint x) { return null; }",
                 "    //@ model pure static long[] p3(long x) { return null; }",
                 "    //@ model pure static \\real[] p3(\\real x) { return null; }",
                 "    //@ model pure static double[] p4(double x) { return null; }",
                 "    //@ model pure static \\bigint[] p4(\\bigint x) { return null; }",
                 "    //@ model pure static Object[] p5(BigInteger x) { return null; }",
                 "    //@ model pure static \\real[] p5(\\real x) { return null; }"]
    body = [cls('Args')] + L + funs + over
    base = len(HEAD.split('\n')) - 1 + len(body)
    ls, cs = conv_matrix(java, 'args')
    rows = [(base + k + 1, c) for k, c in enumerate(cs)]
    body += ls
    const = [('a_b(5);', False, True, 'k1'), ('a_s(5);', False, True, 'k2'), ('a_ch(5);', False, True, 'k3'),
             ('a_g(5);', True, False, 'k4'), ('a_r(2.5);', True, False, 'k5'), ('a_B(5);', False, False, 'k6')]
    const = [x for x in const if not java or x[2]]
    line, c = method_line(java, 'constants', [], const, 'errors: 5 to byte, short, char; 5 to BigInteger')
    body.append(line); rows.append((base + len(ls) + 1, c))
    ov = [('long[] q1 = p1(i);', True, True, 'o1'), ('int[] q2 = p1(I);', True, True, 'o2')]
    if not java:
        ov += [('\\bigint[] q3 = p2(i);', True, False, 'o3'), ('int[] q4 = p2(I);', True, False, 'o4'),
               ('long[] q5 = p3(i);', True, False, 'o5'), ('var q6 = p4(i);', False, False, 'o6'),
               ('Object[] q7 = p5(B);', True, False, 'o7'), ('\\real[] q8 = p5(g);', True, False, 'o8')]
    line, c = method_line(java, 'overloads', ['int', 'Integer', '\\bigint', 'BigInteger'], ov,
                          'error: p4(i) is ambiguous, as double and \\bigint are unrelated')
    body.append(line); rows.append((base + len(ls) + 2, c))
    out['gitbug1298args'] = ('Args.java', assemble(body, len(L)), rows)

    # casts
    L = ["// Cast conversions (#1298), as in javac's casting context: each line casts x to each type; its comment lists",
         "// the casts that are allowed, and every other cast is an error. A boxed value is not unboxed and then",
         "// narrowed, nor narrowed and then boxed; \\real has no boxed type."]
    body = [cls('Casts')] + L
    base = len(HEAD.split('\n')) - 1 + len(body)
    ls, cs = conv_matrix(java, 'cast')
    rows = [(base + k + 1, c) for k, c in enumerate(cs)]
    body += ls
    if not java:
        nulls = [('\\bigint n1 = (\\bigint)null;', False, False, 'n1'), ('\\real n2 = (\\real)null;', False, False, 'n2'),
                 ('BigInteger n3 = (BigInteger)null;', True, False, 'n3'), ('Object n4 = (Object)null;', True, False, 'n4')]
        line, c = method_line(java, 'nulls', [], nulls, 'errors: null to \\bigint, \\real')
        body.append(line); rows.append((base + len(ls) + 1, c))
    out['gitbug1298casts'] = ('Casts.java', assemble(body, len(L)), rows)

    # operators
    L = ["// Operators (#1298), as in javac: binary numeric promotion, unboxing (BigInteger to \\bigint, BigDecimal to",
         "// \\real), shifts typed by their promoted left operand, numeric or reference equality, and ?:. ty(e) has a",
         "// result type that names the type of e exactly (arrays are invariant), so each declaration checks the",
         "// operator's result type; a declaration with var is an error. Each line has x on the left of each type."]
    body = [cls('Ops')] + L + tyfuns(java)
    base = len(HEAD.split('\n')) - 1 + len(body)
    rows = []
    allv = params(OPS + ['byte','char','float'], java)
    k = 0
    for op in ['+', '&', '<<', '<', '==', '?:']:
        for x in OPS:
            if java and x not in JAVA: continue
            cl = []
            for y in OPS:
                jonly = x in JAVA and y in JAVA
                if java and not jonly: continue
                r = binop(op, x, y)
                e = ('c ? %s : %s' if op == '?:' else '%s ' + op + ' %s') % (V[x], V[y])
                v = 'v%d' % (len(cl) + 1)
                if java: text = 'String %s = ty(%s);' % (v, e)
                else: text = ('%s %s = ty(%s);' % (arr(r), v, e)) if r else ('var %s = ty(%s);' % (v, e))
                cl.append((text, r, jonly, '%s %s %s' % (x, op, y)))
            name = {'+':'plus','&':'and','<<':'shl','<':'lt','==':'eq','?:':'cond'}[op] + '_' + x.replace('\\', '')
            line, c = method_line(java, name, [], cl)
            line = line.replace('(%s) {' % '', '(%s) {' % allv, 1)
            # recompute cell offsets after inserting the parameters
            shift = len(allv)
            c = [(a + shift, b + shift, t, j, lab) for (a, b, t, j, lab) in c]
            body.append(line); rows.append((base + k + 1, c)); k += 1
    # unary and small types
    cl = []
    for x in OPS:
        for op in ['-', '~']:
            jonly = x in JAVA
            if java and not jonly: continue
            ux = U(x)
            r = unary(ux) if (op == '-' and ux in NUM) or (op == '~' and ux in INTEGRAL) else None
            e = op + V[x]
            v = 'u%d' % (len(cl) + 1)
            if java: text = 'String %s = ty(%s);' % (v, e)
            else: text = ('%s %s = ty(%s);' % (arr(r), v, e)) if r else ('var %s = ty(%s);' % (v, e))
            cl.append((text, r, jonly, op + x))
    line, c = method_line(java, 'unary', [], cl)
    line = line.replace('() {', '(%s) {' % allv, 1)
    c = [(a + len(allv), b + len(allv), t, j, lab) for (a, b, t, j, lab) in c]
    body.append(line); rows.append((base + k + 1, c)); k += 1
    if not java:
        cl = []
        for x, op, y in [('byte','+','\\bigint'), ('char','+','\\bigint'), ('float','+','\\bigint'), ('float','<','\\real'),
                         ('byte','<<','\\bigint'), ('\\bigint','<<','char'), ('char','?:','\\bigint'), ('float','?:','\\bigint'),
                         ('\\bigint','==','null'), ('\\real','!=','null'), ('BigInteger','==','null'), ('\\bigint','?:','null')]:
            r = {('\\bigint','==','null'): None, ('\\real','!=','null'): None, ('BigInteger','==','null'): 'boolean',
                 ('\\bigint','?:','null'): 'BigInteger'}.get((x, op, y)) if y == 'null' else binop(op, x, y)
            e = ('c ? %s : %s' if op == '?:' else '%s ' + op + ' %s') % (V[x], V.get(y, y))
            v = 'w%d' % (len(cl) + 1)
            text = ('%s %s = ty(%s);' % (arr(r), v, e)) if r else ('var %s = ty(%s);' % (v, e))
            cl.append((text, r, False, '%s %s %s' % (x, op, y)))
        line, c = method_line(java, 'smallTypes', [], cl)
        line = line.replace('() {', '(%s) {' % allv, 1)
        c = [(a + len(allv), b + len(allv), t, j, lab) for (a, b, t, j, lab) in c]
        body.append(line); rows.append((base + k + 1, c)); k += 1
    if not java:
        cl = [('Object x1 = B + B;', None, False, 'java B + B'), ('boolean x2 = i < B;', None, False, 'java i < B'),
              ('Number x3 = c ? B : 1;', 'Number', False, 'java c ? B : 1')]
        line, c = method_line(False, 'javaCode', ['int', 'BigInteger', 'boolean'], cl,
                              'in Java code, BigInteger is not unboxed: errors on B + B and i < B')
        n = len('//@ model ')
        line = line.replace('//@ model static', 'static', 1)
        c = [(a - n, b - n, t, j, lab) for (a, b, t, j, lab) in c]
        body.append(line); rows.append((base + k + 1, c)); k += 1
    out['gitbug1298ops'] = ('Ops.java', assemble(body, len(L)), rows)

    # compound assignment and ++
    L = ["// Compound assignment (#1298), as in javac: t op= x is t = (T)(t op x), so it is allowed if t op x is and its",
         "// result may be cast to T. Each line updates t of one type by x of each type; its comment lists the types",
         "// of x that are allowed. The last line checks ++, which is allowed if t + 1 may be cast to T."]
    body = [cls('Compound')] + L
    base = len(HEAD.split('\n')) - 1 + len(body)
    rows = []
    k = 0
    for op in ['+', '&', '<<']:
        for t in OPS:
            if java and t not in JAVA: continue
            cl = []
            for s in OPS:
                jonly = t in JAVA and s in JAVA
                if java and not jonly: continue
                cl.append(('%s %s= %s;' % (V[t], op, V[s]), compound(op, t, s), jonly, '%s %s= %s' % (t, op, s)))
            ok = [s for s in OPS if compound(op, t, s)]
            name = {'+':'plus','&':'and','<<':'shl'}[op] + '_' + t.replace('\\', '')
            line, c = method_line(java, name, [], cl, 'OK: ' + (' '.join(ok) if ok else 'none'))
            line = line.replace('() {', '(%s) {' % params(OPS, java), 1)
            sh = len(params(OPS, java))
            c = [(a + sh, b + sh, tt, j, lab) for (a, b, tt, j, lab) in c]
            body.append(line); rows.append((base + k + 1, c)); k += 1
    cl = []
    for t in OPS:
        if java and t not in JAVA: continue
        cl.append(('%s++;' % V[t], compound('+', t, 'int'), t in JAVA, t + '++'))
    ok = [t for t in OPS if compound('+', t, 'int')]
    line, c = method_line(java, 'increment', [], cl, 'OK: ' + ' '.join(ok))
    line = line.replace('() {', '(%s) {' % params(OPS, java), 1)
    sh = len(params(OPS, java))
    c = [(a + sh, b + sh, tt, j, lab) for (a, b, tt, j, lab) in c]
    body.append(line); rows.append((base + k + 1, c)); k += 1
    out['gitbug1298compound'] = ('Compound.java', assemble(body, len(L)), rows)
    return out

def diags(path):
    """[(line, col, message)] from javac -XDrawDiagnostics style or OpenJML expected output"""
    res = []
    for l in open(path):
        m = re.match(r'(?:\S*/)?\w+\.java:(\d+):(\d+): (.*)', l) or None
        if m: res.append((int(m.group(1)), int(m.group(2)), m.group(3)))
    return res

def check(root, jdir):
    jml, java = gen(False), gen(True)
    bad = 0
    for d, (fn, text, rows) in jml.items():
        src = text.split('\n')
        got = {}
        for (ln, col, msg) in diags(os.path.join(root, d, 'diags')):
            got.setdefault(ln, []).append((col, msg))
        # javac truth for Java-only cells, by label
        jtruth = {}
        jfn, jtext, jrows = java[d]
        jd = {}
        for (ln, col, msg) in diags(os.path.join(jdir, d, 'diags')):
            jd.setdefault(ln, []).append((col, msg))
        for ln, cells in jrows:
            for (a, b, truth, jonly, lab) in cells:
                ms = [m for (col, m) in jd.get(ln, []) if a < col <= b]
                if d == 'gitbug1298ops':
                    # the result type from "incompatible types: T[] cannot be converted to java.lang.String"
                    t = None
                    if any('java.lang.String' not in m for m in ms): ms = []  # an operator error
                    for m in ms:
                        mm = re.search(r'compiler.misc.inconvertible.types: (\S+)\[\], java.lang.String', m) \
                             or re.search(r'incompatible.types: (\S+)\[\]', m)
                        mm = re.search(r'(\S+)\[\], java.lang.String', m)
                        if mm: t = mm.group(1)
                    jtruth[lab] = None if t is None else t
                else:
                    jtruth[lab] = not ms
        spans = {ln: cells for ln, cells in rows}
        for ln, lst in got.items():
            for (col, m) in lst:
                hits = [1 for (a, b, *_ ) in spans.get(ln, []) if a < col <= b]
                if not hits: print('OUTSIDE', d, ln, col, m[:150]); bad += 1
            for (a, b, *_ ) in spans.get(ln, []):
                k = [m for (col, m) in lst if a < col <= b]
                if len(k) > 1: print('MULTIPLE', d, ln, k[:3])
        for ln, cells in rows:
            for (a, b, truth, jonly, lab) in cells:
                ms = [m for (col, m) in got.get(ln, []) if a < col <= b]
                if jonly:
                    jt = jtruth.get(lab, 'MISSING')
                    if d == 'gitbug1298ops':
                        jt = None if jt is None else ('Object' if jt in ('java.lang.Object',) else jt)
                        mine = None if truth is None else ('Object' if arr(truth) == 'Object[]' else truth)
                        if jt != mine: print('RULES vs javac', d, lab, 'javac:', jt, 'rules:', truth)
                        truth = jt
                    else:
                        if jt != truth: print('RULES vs javac', d, lab, 'javac:', jt, 'rules:', truth)
                        truth = jt
                expect_ok = bool(truth)
                if expect_ok == bool(ms):
                    bad += 1
                    print('MISMATCH', d, ln, lab, 'expected', 'ok' if expect_ok else 'error', 'got', ms[:2])
    print('mismatches', bad)

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd in ('write', 'java'):
        out = gen(cmd == 'java')
        for d, (fn, text, rows) in out.items():
            os.makedirs(os.path.join(sys.argv[2], d), exist_ok=True)
            open(os.path.join(sys.argv[2], d, fn), 'w').write(text)
    else:
        check(sys.argv[2], sys.argv[3])
