// The modifiers are in Test.jml; only the methods labeled BAD may be reported
public class Test {
    static void m() { //@ check false;
    }
    static void bad() { //@ check false; // BAD
    }
    static class N {
        static void m() { //@ check false;
        }
    }
    static class B {
        static void bad() { //@ check false; // BAD
        }
    }
    public static void main(String... args) {
        m();
        bad();
        N.m();
        B.bad();
        Top.m();
        Top.N.m();
        Top2.m();
    }
}
class Top {
    static void m() { //@ check false;
    }
    static class N {
        static void m() { //@ check false;
        }
    }
}
class Top2 {
    static void m() { //@ check false;
    }
}
