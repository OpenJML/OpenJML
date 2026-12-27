// RAC checks a code spec case at a call only if the receiver's class does not override the method (#1256, #1263)
public class TestJava {
    static class Base {
        //@ public code normal_behavior
        //@   requires i > 0;
        //@   ensures \result == 1;
        public int m(int i) { return i; }
    }

    static class Sub extends Base {
        @Override public int m(int i) { return 2; }

        public int sup() { return super.m(3); }
    }

    static final class Fin extends Base { }

    public static void main(String... args) {
        Base b = new Sub();
        System.out.println("override " + b.m(0)); // no reports
        System.out.println("base ok " + new Base().m(1)); // no reports
        System.out.println("base " + new Base().m(2)); // postcondition
        System.out.println("base " + new Base().m(0)); // precondition
        System.out.println("super " + new Sub().sup()); // postcondition
        System.out.println("final " + new Fin().m(4)); // postcondition
        System.out.println("END");
    }
}
