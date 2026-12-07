#!/usr/bin/env python3
"""Rewrite JML in .jml files for ESC efficiency:
  (a) adjacent range conjuncts 'L <= X && X < R' -> chained 'L <= X < R'
  (b) '&&' -> '&' and '||' -> '|' where the right operand does not need the left for well-definedness.
Usage: effops.py [--dry] [--log LOG] files...
"""
import re, sys

KEYWORDS = set("""requires ensures pre post invariant initially constraint axiom assert assume signals signals_only
assignable modifies modifiable accessible reads writes also diverges when represents measured_by decreases
loop_invariant maintaining loop_decreases decreasing return if while for else yields captures callable
working_space duration in maps loop_writes loop_modifies set ghost model static final public private protected
instance normal_behavior exceptional_behavior behavior behaviour normal_behaviour exceptional_behaviour
spec_public spec_protected pure spec_pure strictly_pure no_state non_null nullable helper implies_that for_example
requires_free exsures recommends old forall code_java_math code_safe_math code_bigint_math spec_java_math
spec_safe_math spec_bigint_math readonly monitored uninitialized query secret function inline type
static_initializer initializer immutable non_null_by_default nullable_by_default extract""".split())
SIGNALS = {"signals", "signals_redundantly", "exsures", "exsures_redundantly"}
STOPS = {";", ",", "{", "}", "=", "->", "?", ":", "==>", "<==", "<==>", "<=!=>", "BOUNDARY",
         "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=", ">>>=",
         "\\forall", "\\exists", "\\sum", "\\product", "\\num_of", "\\max", "\\min", "\\choose", "\\let"}
REL = {"<", "<=", ">", ">="}
GUARD_WORDS = {"null", "instanceof", "\\typeof", "<:", "\\nonnullelements", "\\elemtype", "length", "size"}
OPEN = {"(": ")", "[": "]", "{": "}"}

TOKRE = re.compile(r'''
   (?P<str>"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*')
 | (?P<id>\\?[A-Za-z_$][\w$]*)
 | (?P<num>\d[\w.]*)
 | (?P<op><=!=>|<==>|<==|==>|<:=|<\#=|<\#|>>>=|<<=|>>=|>>>|<<|>>|&&|\|\||==|!=|<=|>=|<:|\+=|-=|\*=|/=|%=|&=|\|=|\^=|->|::|\+\+|--|\.\.\.|[^\s\w])
''', re.X)

class Tok:
    __slots__ = ("t", "s", "e")
    def __init__(self, t, s, e): self.t, self.s, self.e = t, s, e
    def __repr__(self): return self.t

def jml_regions(src):
    """Yield (start, end) spans of JML text, and 'B' markers where Java code intervenes."""
    i, n = 0, len(src)
    out = []
    java_since = False
    while i < n:
        c = src[i]
        if src.startswith("//", i):
            m = re.match(r'//(?:[+-][A-Za-z0-9_]+)*@', src[i:])
            eol = src.find("\n", i)
            eol = n if eol < 0 else eol
            if m:
                if java_since: out.append("B")
                java_since = False
                # JML line: stop at a nested '//' comment (outside strings)
                j = i + m.end()
                end = eol
                k = j
                while k < eol:
                    if src[k] in "\"'":
                        q = src[k]; k += 1
                        while k < eol and src[k] != q:
                            k += 2 if src[k] == "\\" else 1
                    elif src.startswith("//", k):
                        end = k; break
                    k += 1
                out.append((j, end))
            i = eol
        elif src.startswith("/*", i):
            m = re.match(r'/\*(?:[+-][A-Za-z0-9_]+)*@', src[i:])
            close = src.find("*/", i + 2)
            close = n if close < 0 else close
            if m:
                if java_since: out.append("B")
                java_since = False
                out.append((i + m.end(), close))
            i = close + 2
        elif c in "\"'":
            q = c; i += 1
            while i < n and src[i] != q:
                i += 2 if src[i] == "\\" else 1
            i += 1; java_since = True
        else:
            if not c.isspace(): java_since = True
            i += 1
    return out

def tokenize(src):
    toks = []
    for r in jml_regions(src):
        if r == "B":
            toks.append(Tok("BOUNDARY", -1, -1)); continue
        s, e = r
        text = src[s:e]
        pos = 0
        while pos < len(text):
            if text[pos].isspace() or text[pos] == "@":
                pos += 1; continue
            if text.startswith("//", pos):   # comment inside a block annotation
                nl = text.find("\n", pos); pos = len(text) if nl < 0 else nl; continue
            if text.startswith("(*", pos):    # informal description
                cl = text.find("*)", pos); pos = len(text) if cl < 0 else cl + 2; continue
            m = TOKRE.match(text, pos)
            if not m:
                pos += 1; continue
            toks.append(Tok(m.group(0), s + m.start(), s + m.end()))
            pos = m.end()
    return toks

# ---------- structure: units are tokens or groups (open, inner units, close) ----------
class Group:
    __slots__ = ("open", "inner", "close")
    def __init__(self, o, inner, c): self.open, self.inner, self.close = o, inner, c
    @property
    def s(self): return self.open.s
    @property
    def e(self): return self.close.e if self.close else self.open.e
    @property
    def t(self): return self.open.t + "..."

def build(toks):
    stack = [[]]
    opens = []
    for tk in toks:
        if tk.t in OPEN:
            opens.append(tk); stack.append([])
        elif tk.t in (")", "]", "}") and opens:
            inner = stack.pop(); o = opens.pop()
            stack[-1].append(Group(o, inner, tk))
        else:
            stack[-1].append(tk)
    while opens:  # unbalanced: flatten
        inner = stack.pop(); o = opens.pop()
        stack[-1].append(Group(o, inner, None))
    return stack[0]

def flat(units):
    for u in units:
        if isinstance(u, Group):
            yield u.open; yield from flat(u.inner)
            if u.close: yield u.close
        else:
            yield u

def text_of(units): return "".join(t.t for t in flat(units))

def is_tok(u, *vals): return not isinstance(u, Group) and u.t in vals

# ---------- analysis ----------
def ident(t): return re.match(r'\\?[A-Za-z_$]', t) is not None and t not in ("true", "false")

def top_idents(units):
    """Identifiers not inside index brackets or call arguments."""
    res = set()
    for u in units:
        if isinstance(u, Group):
            if u.open.t == "(":
                # parenthesized subexpression (not call args): look inside
                pass
            continue
        if ident(u.t): res.add(u.t)
    # parenthesized subexpressions that are not call args
    for k, u in enumerate(units):
        if isinstance(u, Group) and u.open.t == "(" and not (k > 0 and not isinstance(units[k-1], Group) and ident(units[k-1].t)):
            res |= top_idents(u.inner)
    return res - {"this", "\\old", "\\pre"}

def risky_idents(units):
    """Identifiers whose value matters for well-definedness: index expressions, array receivers,
    call arguments, divisors."""
    res = set()
    for k, u in enumerate(units):
        if isinstance(u, Group):
            prev = units[k-1] if k > 0 else None
            if u.open.t == "[":
                res |= {t.t for t in flat(u.inner) if ident(t.t)}
                if prev is not None and not isinstance(prev, Group) and ident(prev.t): res.add(prev.t)
                res |= risky_idents(u.inner)
            elif u.open.t == "(" and prev is not None and not isinstance(prev, Group) and ident(prev.t) \
                    and not prev.t.startswith("\\"):
                res |= {t.t for t in flat(u.inner) if ident(t.t)}
            else:
                res |= risky_idents(u.inner)
        elif u.t in ("/", "%") and k + 1 < len(units):
            j = k + 1   # the divisor: a primary with its selectors and calls
            prim = [units[j]]
            while j + 1 < len(units) and (isinstance(units[j+1], Group) and units[j+1].open.t in "([" or
                                          is_tok(units[j+1], ".") or (is_tok(units[j], ".") and ident(units[j+1].t))):
                j += 1; prim.append(units[j])
            res |= {t.t for t in flat(prim) if ident(t.t)}
    return res - {"this"}

def has_call_or_index(units):
    for k, u in enumerate(units):
        if isinstance(u, Group):
            if u.open.t == "[": return True
            prev = units[k-1] if k > 0 else None
            if u.open.t == "(" and prev is not None and not isinstance(prev, Group) and ident(prev.t) \
                    and not prev.t.startswith("\\"):
                return True
            if has_call_or_index(u.inner): return True
        elif u.t in ("/", "%"):
            return True
    return False

def has_cast(units):
    for k, u in enumerate(units):
        if isinstance(u, Group) and u.open.t == "(" and k + 1 < len(units):
            nxt = units[k+1]
            inner = [t.t for t in flat(u.inner)]
            if inner and all(ident(x) or x in (".", "<", ">", ",", "?", "[", "]") for x in inner) \
                    and (isinstance(nxt, Group) or ident(nxt.t)) \
                    and not (k > 0 and not isinstance(units[k-1], Group) and ident(units[k-1].t)):
                return True
        if isinstance(u, Group) and has_cast(u.inner): return True
    return False

def top_ops(units): return [u.t for u in units if not isinstance(u, Group) and not ident(u.t) and not re.match(r'\d|["\']', u.t)]

def is_boolean_term(units):
    ops = top_ops(units)
    return not any(o in REL or o in ("==", "!=", "<:") for o in ops)

TOTAL_PREDICATES = set("""isNaN isInfinite isFinite isPositiveZero isNegativeZero isFiniteOdd isFiniteEven
isLetter isDigit isLetterOrDigit isUpperCase isLowerCase isTitleCase isWhitespace isSpaceChar isIdentifierIgnorable
isJavaIdentifierStart isJavaIdentifierPart isUnicodeIdentifierStart isUnicodeIdentifierPart isISOControl isSurrogate
isHighSurrogate isLowSurrogate isValidCodePoint isBmpCodePoint isSupplementaryCodePoint isDefined isAlphabetic
isIdeographic isMirrored isLeap equals equalsIgnoreCase booleanValue startsWith endsWith""".split())
QUANTS = {"\\forall", "\\exists"}

def boolean_guard(p):
    """True if operand p is a boolean term that might establish a precondition of a later operand."""
    if len(p) == 1 and isinstance(p[0], Group) and p[0].open.t == "(":
        inner = p[0].inner
        if inner and not isinstance(inner[0], Group) and inner[0].t in QUANTS: return 0
        parts = [[]]
        for u in inner:
            if is_tok(u, "&&", "||", "&", "|"): parts.append([])
            else: parts[-1].append(u)
        return max([boolean_guard(part) for part in parts if part] or [0])
    if not is_boolean_term(p): return 0
    q = p[1:] if p and is_tok(p[0], "!") else p
    if len(q) == 1 and isinstance(q[0], Group): return boolean_guard(q)
    calls = []
    for k, u in enumerate(q):
        if isinstance(u, Group) and u.open.t == "[": return 1
        if isinstance(u, Group) and u.open.t == "(" and k > 0 and not isinstance(q[k-1], Group) and ident(q[k-1].t):
            calls.append(q[k-1].t)
    if not calls: return 1
    calls = [c for c in calls if c not in TOTAL_PREDICATES and not c.startswith("\\")]
    if not calls: return 0
    if all(re.match(r"(is|has|can|contains)([A-Z]|$)", c) for c in calls): return 1
    return 2

def standalone_idents(units):
    """Identifiers used as values themselves (not as a receiver, array, or callee), outside call arguments."""
    res = set()
    for k, u in enumerate(units):
        prv = units[k-1] if k > 0 else None
        nxt = units[k+1] if k + 1 < len(units) else None
        if isinstance(u, Group):
            is_args = u.open.t == "(" and prv is not None and not isinstance(prv, Group) and ident(prv.t)
            if u.open.t == "(" and not is_args: res |= standalone_idents(u.inner)
            continue
        if ident(u.t) and not is_tok(prv, ".") if prv is not None else ident(u.t):
            if nxt is None or not (is_tok(nxt, ".") or isinstance(nxt, Group) and nxt.open.t in "(["):
                res.add(u.t)
    return res

def call_receivers(units):
    res = set()
    fl = list(flat(units))
    for k in range(len(fl) - 3):
        if ident(fl[k].t) and fl[k+1].t == "." and ident(fl[k+2].t) and fl[k+3].t == "(":
            res.add(fl[k].t)
    return res

def arith_idents(units):
    """Identifiers in int/long arithmetic (binary + - *, or unary -) that could overflow; none if \\bigint or \\real appears."""
    fl = list(flat(units))
    if any(t.t in ("\\bigint", "\\real") for t in fl): return set()
    res = set()
    def operand(u): return isinstance(u, Group) and u.open.t in "([" or not isinstance(u, Group) and (ident(u.t) or re.match(r"\d", u.t))
    def walk(us):
        nonlocal res
        for k, u in enumerate(us):
            if isinstance(u, Group):
                walk(u.inner); continue
            if u.t in ("+", "-", "*") and k + 1 < len(us):
                binary = k > 0 and operand(us[k-1])
                if binary or u.t == "-":
                    # a field selected with '.' (b.length) is not a variable a comparison can bound
                    if binary and not (k > 1 and is_tok(us[k-2], ".")):
                        res |= {t.t for t in flat([us[k-1]]) if ident(t.t)}
                    res |= {t.t for t in flat([us[k+1]]) if ident(t.t)}
    walk(units)
    return res - {"this"}

def is_comparison(units):
    return any(o in REL or o in ("==", "!=") for o in top_ops(units))

def compared_idents(units, mode="and"):
    """Identifiers that are a whole side of a top-level comparison (x >= 0, 0 <= x < n). A parenthesized
    conjunction bounds its variables when true (mode "and"), a disjunction when false (mode "or")."""
    if len(units) == 1 and isinstance(units[0], Group) and units[0].open.t == "(":
        parts, conns, part = [], set(), []
        for u in units[0].inner + [None]:
            if u is None or is_tok(u, "&&", "||", "&", "|"):
                parts.append(part); part = []
                if u is not None: conns.add("and" if u.t in ("&&", "&") else "or")
            else: part.append(u)
        if conns and conns != {mode}: return set()
        res = set()
        for part in parts: res |= compared_idents(part, mode)
        return res
    sides, cur = [], []
    for u in units:
        if is_tok(u, *REL, "==", "!="): sides.append(cur); cur = []
        else: cur.append(u)
    sides.append(cur)
    if len(sides) < 2: return set()
    return {s[0].t for s in sides if len(s) == 1 and not isinstance(s[0], Group) and ident(s[0].t)}

def guard_reason(P, C, overflow=True, mode="and"):
    """Return a reason if operand C may need operands P for well-definedness, else None."""
    c_risky = has_call_or_index(C) or has_cast(C)
    c_deref = any(t.t in (".", "(", "[") for t in flat(C)) or c_risky
    for p in P:
        words = {t.t for t in flat(p)}
        if words & {"null", "instanceof", "\\typeof", "<:", "\\nonnullelements", "\\elemtype", "\\fresh"} and c_deref:
            return "null/type guard"
        if boolean_guard(p) == 2: return "model predicate"
        shared = standalone_idents(p) & call_receivers(C)
        if shared: return "receiver " + ",".join(sorted(shared))
        if overflow:
            shared = compared_idents(p, mode) & arith_idents(C)
            if shared: return "overflow " + ",".join(sorted(shared))
        if not c_risky: continue
        if boolean_guard(p):
            return "boolean-term guard"
        if any(re.match(r'(is|has|can|contains)[A-Z]|contains$|length$|size$', w) for w in words):
            return "size/predicate guard"
        shared = top_idents(p) & risky_idents(C)
        if shared: return "shared " + ",".join(sorted(shared))
    if has_cast(C) and any(boolean_guard(p) for p in P): return "cast"
    return None

def rel_chain(units):
    """If units is a pure relational chain t0 r t1 r t2..., return (terms, ops) normalized ascending."""
    terms, ops, cur = [], [], []
    for u in units:
        if not isinstance(u, Group) and u.t in REL:
            if not cur: return None
            terms.append(cur); ops.append(u.t); cur = []
        else:
            if not isinstance(u, Group) and u.t in ("==", "!=", "&", "|", "^", "instanceof", "<:", "&&", "||", "!", "~"):
                return None
            cur.append(u)
        if not isinstance(u, Group) and u.t == "BOUNDARY": return None
    if not ops or not cur: return None
    terms.append(cur)
    up = {o in ("<", "<=") for o in ops}
    if len(up) != 1: return None
    if not up.pop():
        terms = terms[::-1]; ops = [{">": "<", ">=": "<="}[o] for o in ops[::-1]]
    return terms, ops

def split_top(units, op):
    parts, cur, seps = [], [], []
    for u in units:
        if is_tok(u, op):
            parts.append(cur); seps.append(u); cur = []
        else:
            cur.append(u)
    parts.append(cur)
    return parts, seps

class Rewriter:
    def __init__(self, src, fname, log):
        self.src, self.fname, self.log = src, fname, log
        self.edits = []
        self.cons_has_cast = False
        self.stats = dict(amp=0, bar=0, merge=0, kept_and=0, kept_or=0)

    def line(self, pos): return self.src.count("\n", 0, pos) + 1

    def snippet(self, units):
        if not units: return ""
        s = units[0].s; e = units[-1].e
        return re.sub(r'\s*\n\s*(//[-+A-Za-z0-9_]*@|@)*\s*', ' ', self.src[s:e])

    def sequence(self, units):
        # recurse into groups
        for u in units:
            if isinstance(u, Group): self.sequence(u.inner)
        # split into segments at stops / keywords
        seg = []
        skip_next_group = False
        for idx, u in enumerate(units):
            if skip_next_group and isinstance(u, Group) and u.open.t == "(":
                skip_next_group = False
                self.segment(seg); seg = []; continue
            skip_next_group = False
            nxt = units[idx+1] if idx + 1 < len(units) else None
            prv = units[idx-1] if idx > 0 else None
            used_as_name = (nxt is not None and is_tok(nxt, ".", "=", "==", "!=")) \
                or is_tok(prv, ".") if prv is not None else False
            if not isinstance(u, Group) and (u.t in STOPS or
                    ((u.t in KEYWORDS or u.t.endswith("_redundantly")) and not used_as_name)):
                self.cons_has_cast = False
                if u.t == "==>":
                    cons = []
                    for v in units[idx+1:]:
                        if is_tok(v, ";", ",", "BOUNDARY"): break
                        cons.append(v)
                    self.cons_has_cast = has_cast(cons)
                self.segment(seg); seg = []
                self.cons_has_cast = False
                if u.t in SIGNALS: skip_next_group = True
                continue
            seg.append(u)
        self.segment(seg)

    def segment(self, units):
        if not units: return
        ors, orseps = split_top(units, "||")
        if any(not p for p in ors):
            self.log.append(f"SKIP-empty-operand {self.fname}:{self.line(units[0].s)} {self.snippet(units)}")
            return
        and_info = []   # for each or-part: (operands, has kept && at top)
        for part in ors:
            kept = self.and_chain(part)
            and_info.append(kept)
        if len(ors) < 2: return
        # or-chain gaps
        start = 0
        conv = []
        for g in range(len(orseps)):
            P = ors[start:g+1]; C = ors[g+1]
            why = guard_reason(P, C, mode="or")
            if why:
                self.stats["kept_or"] += 1
                self.log.append(f"KEEP || {self.fname}:{self.line(orseps[g].s)} [{why}] {self.snippet(units)}")
                start = g + 1; conv.append(False)
            else:
                conv.append(True)
                if has_call_or_index(C) or has_cast(C):
                    self.log.append(f"CONV || {self.fname}:{self.line(orseps[g].s)} P=[{' || '.join(self.snippet(x) for x in P)}] C=[{self.snippet(C)}]")
                self.edits.append((orseps[g].s, orseps[g].e, "|"))
                self.stats["bar"] += 1
        for k, part in enumerate(ors):
            adj = (k > 0 and conv[k-1]) or (k < len(conv) and conv[k])
            if adj and and_info[k] and part:
                self.edits.append((part[0].s, part[0].s, "("))
                self.edits.append((part[-1].e, part[-1].e, ")"))
        if not all(conv):
            self.wrap_runs(ors, conv)

    def and_chain(self, units):
        """Process an and-chain; return True if a top-level && remains."""
        ops, seps = split_top(units, "&&")
        if len(ops) < 2: return False
        if any(not o for o in ops): return True
        # (a) merge adjacent relational operands into chains
        merged = []   # list of (operand units list, chain or None, original operand indices)
        for k, o in enumerate(ops):
            ch = rel_chain(o)
            if merged and ch and merged[-1][1]:
                terms, rops = merged[-1][1]
                t2, r2 = ch
                key = lambda t: text_of(t)
                newch = None
                lit = lambda t: re.fullmatch(r"-?[\d.]+[LlFfDd]?|'.*'|-?[\d.]+[eE][-+]?\d+[FfDd]?", key(t)) is not None
                if lit(terms[-1]) and key(terms[-1]) == key(t2[0]) or lit(terms[0]) and key(t2[-1]) == key(terms[0]):
                    pass
                elif key(terms[-1]) == key(t2[0]):
                    newch = (terms + t2[1:], rops + r2)
                elif key(t2[-1]) == key(terms[0]):
                    newch = (t2 + terms[1:], r2 + rops)
                if newch:
                    simple = key(terms[-1]) == key(t2[0]) and merged[-1][3] is not None \
                        and rel_chain(o)[0][0][0] is o[0]
                    first = ops[merged[-1][2][0]]
                    span_s, span_e = first[0].s, o[-1].e
                    if "\n" in self.src[span_s:span_e]:
                        self.log.append(f"NOMERGE-multiline {self.fname}:{self.line(span_s)} {self.snippet(first + o)}")
                    elif guard_reason([sum((ops[i] for i in merged[-1][2]), [])], o, overflow=False):
                        self.log.append(f"NOMERGE-guard {self.fname}:{self.line(span_s)} {self.snippet(first + o)}")
                    else:
                        dels = merged[-1][3] + [(terms[-1][-1].e, t2[0][-1].e)] if simple else None
                        merged[-1] = (merged[-1][0] + o, newch, merged[-1][2] + [k], dels)
                        continue
            fwd = ch is not None and ch[0][0][0] is o[0]
            merged.append((list(o), ch, [k], [] if fwd else None))
        for m in merged:
            if len(m[2]) > 1 and m[3] is not None:
                for d in m[3]:
                    self.edits.append((d[0], d[1], "DEL"))
                self.stats["merge"] += 1
                self.log.append(f"MERGE {self.fname}:{self.line(ops[m[2][0]][0].s)} (deletion)")
            elif len(m[2]) > 1:
                terms, rops = m[1]
                txt = " ".join(self.src[t[0].s:t[-1].e] + " " + r for t, r in zip(terms, rops)) + " " + \
                      self.src[terms[-1][0].s:terms[-1][-1].e]
                txt = txt.replace("  ", " ")
                self.edits.append((ops[m[2][0]][0].s, ops[m[2][-1]][-1].e, txt))
                self.stats["merge"] += 1
                self.log.append(f"MERGE {self.fname}:{self.line(ops[m[2][0]][0].s)} {txt}")
        # (b) gaps between merged operands
        operands = [m[0] for m in merged]
        gapseps = [seps[m[2][0] - 1] for m in merged[1:]]
        kept_any = False
        start = 0
        conv = []
        for g in range(len(gapseps)):
            P = operands[start:g+1]; C = operands[g+1]
            why = guard_reason(P, C)
            if not why and self.cons_has_cast and any("instanceof" in text_of(o) for o in P + [C]):
                why = "instanceof guards a cast after ==>"
            if why:
                kept_any = True; start = g + 1; conv.append(False)
                self.stats["kept_and"] += 1
                self.log.append(f"KEEP && {self.fname}:{self.line(gapseps[g].s)} [{why}] {self.snippet(units)}")
            else:
                conv.append(True)
                if has_call_or_index(C) or has_cast(C):
                    self.log.append(f"CONV && {self.fname}:{self.line(gapseps[g].s)} P=[{' && '.join(self.snippet(x) for x in P)}] C=[{self.snippet(C)}]")
                self.edits.append((gapseps[g].s, gapseps[g].e, "&"))
                self.stats["amp"] += 1
        # parens for operands with top-level | or ^ next to a converted gap
        for k, o in enumerate(operands):
            adj = (k > 0 and conv[k-1]) or (k < len(conv) and conv[k])
            if adj and any(is_tok(u, "|", "^") for u in o):
                self.edits.append((o[0].s, o[0].s, "("))
                self.edits.append((o[-1].e, o[-1].e, ")"))
        # readability: parenthesize each run of '&'-joined operands when the chain keeps a '&&'
        if kept_any:
            self.wrap_runs(operands, conv)
        return kept_any

    def wrap_runs(self, operands, conv):
        k = 0
        while k < len(conv):
            if conv[k]:
                j = k
                while j < len(conv) and conv[j]: j += 1
                # operands k..j joined by converted gaps
                self.edits.append((operands[k][0].s, operands[k][0].s, "("))
                self.edits.append((operands[j][-1].e, operands[j][-1].e, ")"))
                k = j
            else:
                k += 1

    def run(self):
        toks = tokenize(self.src)
        self.sequence(build(toks))
        # merges supersede the && edits inside their span
        merges = [e for e in self.edits if e[1] > e[0] and e[2] not in ("&", "|")]
        edits = []
        for e in self.edits:
            if e[2] != "DEL" and any(m[0] <= e[0] and e[1] <= m[1] and m != e and not (e[0] == e[1] and e[0] in (m[0], m[1])) for m in merges): continue
            edits.append((e[0], e[1], "" if e[2] == "DEL" else e[2]))
        edits.sort(key=lambda e: (e[0], e[1]), reverse=True)
        out = self.src
        last = None
        for s, e, r in edits:
            if last is not None and e > last:
                raise RuntimeError(f"overlapping edits in {self.fname} at {self.line(s)}")
            out = out[:s] + r + out[e:]
            last = s
        return out

def main():
    args = sys.argv[1:]
    dry = "--dry" in args
    if dry: args.remove("--dry")
    logf = None
    if "--log" in args:
        i = args.index("--log"); logf = args[i+1]; del args[i:i+2]
    log = []
    total = dict(amp=0, bar=0, merge=0, kept_and=0, kept_or=0)
    changed = 0
    for f in args:
        src = open(f, encoding="utf-8").read()
        rw = Rewriter(src, f, log)
        out = rw.run()
        for k in total: total[k] += rw.stats[k]
        if out != src:
            changed += 1
            if not dry:
                open(f, "w", encoding="utf-8").write(out)
    if logf:
        open(logf, "w").write("\n".join(log) + "\n")
    print(f"files changed {changed}; {total}")

if __name__ == "__main__":
    main()
