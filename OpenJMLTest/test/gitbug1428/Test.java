// Under RAC, JML that uses a library model method, which has no executable code, is skipped with a message:
// in particular the precondition of a constructor, which cannot be in a try statement before the super or this call (#1428)
public class Test {
    int n;

    //@ requires Byte.parseable(s);
    Test(String s) { n = 1; }

    // the precondition of the other constructor is evaluated in the call of this(...)
    //@ requires Byte.parseable(s) && k > 0;
    Test(String s, int k) { this(s); n = k; }

    // the preconditions that can be evaluated are still checked
    //@ requires k > 0;
    //@ requires Byte.parseable(s);
    Test(int k, String s) { n = k; }

    static class Derived extends Test {
        //@ requires Byte.parseable(s);
        Derived(String s) { super(s, 5); }
    }

    //@ requires Byte.parseable(s);
    //@ ensures Byte.parseable(s);
    static void method(String s) { System.out.println("body"); }

    static void statements(int a, int b) {
        //@ check a % Math.gcd(a, b) == 0;
        //@ assert a % Math.gcd(a, b) == 0;
        //@ assume a % Math.gcd(a, b) == 0;
        System.out.println("body");
    }

    public static void main(String... args) {
        System.out.println("-- constructor " + new Test("12").n);
        System.out.println("-- this " + new Test("12", 3).n);
        System.out.println("-- super " + new Derived("12").n);
        System.out.println("-- violated " + new Test(0, "12").n);
        System.out.println("-- method");
        method("12");
        System.out.println("-- statements");
        statements(4, 6);
        System.out.println("END");
    }
}
