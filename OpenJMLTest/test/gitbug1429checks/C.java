// With --rac-java-checks a JML expression that is not well-defined fails a check before its evaluation throws an exception.
// The two are treated alike: there is one report, after which the statement or clause is skipped, except that ghost code
// throws an error (#1429)
public class C {
    static int zero = 0;
    static int /*@ nullable */ [] none = null;
    static Object text = "text";
    //@ requires i >= 0;
    //@ spec_pure
    static int pre(int i) { return i; }

    static void check(int[] a) {
        //@ check 1/zero == 1;
        //@ check a[-1] == 0;
        //@ check a[2] == 0;
        //@ check none[0] == 0;
        //@ check ((Integer)text) == 0;
        //@ check (new int[zero-1]).length == 0;
        //@ check \elemtype(\type(int)) == \type(int);
        System.out.println("after");
    }
    static void old(int[] a) {
        //@ check \old(a[-1]) == 0;
        System.out.println("after");
    }
    static void guarded(int[] a) {
        //@ check zero != 0 ==> 1/zero == 1;
        //@ check zero == 0 || a[-1] == 0;
        System.out.println("after");
    }
    static void loop(int[] a) {
        //@ loop_invariant a[-1] == 0;
        //@ decreases a[-1] - k;
        for (int k = 0; k < 1; k++) { System.out.println("body"); }
    }
    static void ghost(int[] a) {
        //@ ghost int g = a[-1];
        System.out.println("NOT REACHED");
    }
    static void set(int[] a) {
        //@ ghost int g;
        //@ set g = a[-1];
        System.out.println("NOT REACHED");
    }
    // The other clauses are checked
    //@ ensures a[-1] == 0;
    //@ ensures a[0] == 1;
    static void ensures(int[] a) {
        System.out.println("body");
    }
    // Not also reported as false
    //@ requires a[-1] == 0;
    //@ ensures a[0] == 1;
    static void requires(int[] a) {
        System.out.println("body");
    }
    //@ signals (RuntimeException e) a[-1] == 0;
    static void signals(int[] a) {
        throw new RuntimeException("thrown by the program");
    }
    static class Inv {
        int n;
        //@ invariant 1/n == 1;
        /*@ helper */ private Inv(int n) { this.n = n; }
        void m() { System.out.println("body"); }
    }
    static void invariant(int[] a) {
        new Inv(0).m();
    }
    static class Con {
        int n = 1;
        //@ constraint 1/n == \old(n);
        void m() { n = 0; System.out.println("body"); }
    }
    static void constraint(int[] a) {
        new Con().m();
    }
    static class Ini {
        int n;
        //@ initially 1/n == 1;
        Ini() { System.out.println("body"); }
    }
    static void initially(int[] a) {
        new Ini();
    }
    static void call(int[] a) {
        //@ check pre(zero-1) == -1;
        System.out.println("after");
    }

    interface R { void r(int[] a); }

    static void t(String name, R r) {
        System.out.println("-- " + name);
        try {
            r.r(new int[2]);
            System.out.println("completed");
        } catch (Throwable e) {
            /*@ nullable */ Throwable c = e.getCause();
            System.out.println("threw " + e + (c == null ? "" : " from " + c.getClass().getName()));
        }
    }

    public static void main(String... args) {
        t("check", C::check);
        t("old", C::old);
        t("guarded", C::guarded);
        t("loop", C::loop);
        t("ghost", C::ghost);
        t("set", C::set);
        t("ensures", C::ensures);
        t("requires", C::requires);
        t("signals", C::signals);
        t("invariant", C::invariant);
        t("constraint", C::constraint);
        t("initially", C::initially);
        t("call", C::call);
    }
}
