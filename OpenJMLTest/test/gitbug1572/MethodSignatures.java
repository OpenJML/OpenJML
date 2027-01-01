// Issue #1572: a method of an anonymous or local class is matched by --method and --exclude with the signature that
// is printed for it, such as MethodSignatures.1.a(); nullness modifiers are not part of a signature
public class MethodSignatures {
    interface I { void a(); void a(int i); void b(); }

    public void m() {
        I x = new I() {
            public void a() {}
            public void a(int i) {}
            public void b() {}
        };
        I y = new I() {
            public void a() {}
            public void a(int i) {}
            public void b() {}
        };
        class Local {
            void a() {}
            void b() {}
        }
    }

    public void p(/*@ non_null */ Object o) {}
    public void p(/*@ non_null */ String o) {}
    public void q(/*@ nullable */ java.util.List<String> s, int... k) {}
    public void r(/*@ non_null */ Object /*@ nullable */ [] a) {}
}
