// As gitbug1429, for Errors thrown while evaluating JML: they are reported like exceptions, except that execution does not
// continue after an error of the virtual machine, and that the report of a failed assertion is not reported again (#1429)
public class B {
    //@ spec_pure
    static boolean javaError(int i) {
        if (i < 0) throw new IllegalAccessError("i");
        return true;
    }
    //@ spec_pure
    static boolean overflow(int i) {
        if (i < 0) throw new StackOverflowError();
        return true;
    }
    //@ requires i >= 0;
    //@ spec_pure
    static boolean pre(int i) {
        return true;
    }
    static class Bad {
        static int f = 1/(B.zero);
        //@ spec_pure
        static boolean ok(int i) { return true; }
    }
    static int zero = 0;

    static void inCheck(int i) {
        //@ check javaError(i);
        System.out.println("after");
    }
    static void inInitialization(int i) {
        //@ check Bad.ok(i);
        System.out.println("after");
    }
    static void inSet(int i) {
        //@ ghost boolean b;
        //@ set b = javaError(i);
        System.out.println("NOT REACHED");
    }
    static void inOld(int i) {
        System.out.println("before");
        //@ check \old(javaError(i));
        System.out.println("after");
    }
    //@ requires javaError(i);
    //@ ensures javaError(i);
    static void inContract(int i) {
        System.out.println("body");
    }
    static void overflowInCheck(int i) {
        //@ check overflow(i);
        System.out.println("NOT REACHED");
    }
    static void overflowInSet(int i) {
        //@ set overflow(i);
        System.out.println("NOT REACHED");
    }
    //@ ensures overflow(i);
    static void overflowInEnsures(int i) {
        System.out.println("body");
    }
    // The nested failure is a violated precondition; if failures are thrown, it is not also reported as undefined
    static void nestedInCheck(int i) {
        //@ check pre(i);
        System.out.println("after");
    }
    static void nestedInSet(int i) {
        //@ set pre(i);
        System.out.println("after");
    }
    static void nestedInOld(int i) {
        //@ check \old(pre(i));
        System.out.println("after");
    }
    // The program's own errors are unaffected
    static void javaCode(int i) {
        try {
            overflow(i);
        } catch (StackOverflowError e) {
            System.out.println("handler");
        }
        javaError(i);
    }

    interface R { void r(int i); }

    static void t(String name, R r) {
        System.out.println("-- " + name);
        try {
            r.r(-1);
            System.out.println("completed");
        } catch (Throwable e) {
            /*@ nullable */ Throwable c = e.getCause();
            System.out.println("threw " + e + (c == null ? "" : " from " + c.getClass().getName()));
        }
    }

    public static void main(String... args) {
        t("check", B::inCheck);
        t("initialization", B::inInitialization);
        t("set", B::inSet);
        t("old", B::inOld);
        t("contract", B::inContract);
        t("overflow in check", B::overflowInCheck);
        t("overflow in set", B::overflowInSet);
        t("overflow in ensures", B::overflowInEnsures);
        t("nested in check", B::nestedInCheck);
        t("nested in set", B::nestedInSet);
        t("nested in old", B::nestedInOld);
        t("java", B::javaCode);
    }
}
