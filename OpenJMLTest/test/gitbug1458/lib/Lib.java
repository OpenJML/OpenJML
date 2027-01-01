public class Lib {
    public interface Base { void m(int x); }
    public interface I extends Base { void m(int x); }
    public interface K { void m(int x); }

    public static abstract class NoClauses implements I { public void m(int x) {} }
    public static class One extends NoClauses { public void m(int x) {} }
    public static class Two implements I, K { public void m(int x) {} }

    public interface N { void n(String s); }
    public static class Implicit implements N { public void n(String s) {} }

    public static class P { public P(int x) {} }
    public static class Undeclared { public void u(String s) {} }
}
