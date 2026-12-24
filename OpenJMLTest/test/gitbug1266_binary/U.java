// EB.class is compiled from:
//   public enum EB { A { int f() { return 1; } }, B { int f() { return 2; } }; abstract int f(); }
// Only the class file, which is ACC_ABSTRACT, is on the classpath; specs/EB.jml does not say abstract (#1266)
public class U {
    public int m(EB e) {
        return e.f();
    }
}
