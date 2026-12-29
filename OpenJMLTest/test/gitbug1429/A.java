// Under RAC an exception thrown while evaluating JML is reported and does not reach the program. Execution continues,
// except after a set statement or a ghost initializer, where a JmlAssertionError is thrown (#1429)
public class A {
    //@ public normal_behavior
    //@   requires i >= 0;
    //@   ensures \result == i;
    //@ also public exceptional_behavior
    //@   requires i < 0;
    //@   signals_only IllegalArgumentException;
    //@ spec_pure
    public static int m(int i) {
        if (i < 0) throw new IllegalArgumentException();
        return i;
    }

    static void inCheck(int i) {
        //@ check m(i) == i;
    }
    static void inAssert(int i) {
        //@ assert 1/(i+1) == 1;
    }
    static void inAssume(int i) {
        //@ assume m(i) == i;
    }
    static void inUnreachable(int i) {
        if (i > 0) {
            //@ unreachable;
        }
    }
    static void inShow(int i) {
        //@ show m(i);
    }
    static void inPrint(int i) {
        //@ print m(i);
    }
    static void inInvariant(int i) {
        //@ loop_invariant m(i) == i;
        for (int k = 0; k < 1; k++) { System.out.println("body"); }
    }
    static void inDecreases(int i) {
        //@ decreases m(i) - k;
        for (int k = 0; k < 1; k++) { System.out.println("body"); }
    }
    static void inForeach(int[] a, int i) {
        //@ loop_invariant m(i) == i;
        //@ decreases m(i) - \count;
        for (int k: a) { System.out.println("body"); }
    }
    static void inGhost(int i) {
        //@ ghost int g = m(i);
        System.out.println("NOT REACHED");
    }
    static void inFinalGhost(int i) {
        //@ ghost final int g = m(i);
        System.out.println("NOT REACHED");
    }
    static void inSet(int i) {
        //@ ghost int g = 0;
        //@ set g = m(i);
        System.out.println("NOT REACHED");
    }
    static void inOld(int i) {
        //@ check \old(m(i)) == i;
        System.out.println("after");
    }
    static void inSetOld(int i) {
        //@ ghost int g = 0;
        System.out.println("before");
        //@ set g = \old(m(i));
        System.out.println("NOT REACHED");
    }
    //@ ensures \old(m(i)) == i;
    static void inEnsuresOld(int i) {
        System.out.println("body");
    }
    //@ ensures i >= 0 ==> \old(m(i)) == i;
    static void inGuardedOld(int i) {
        System.out.println("body");
    }
    static void inOldIndex(int[] a, int i) {
        //@ check \old(a[m(i)]) == 0;
        System.out.println("after");
    }
    static void inOldArray(int[] a) {
        //@ check \old(a[5]) == 0;
        System.out.println("after");
    }
    //@ requires a.length == 2;
    //@ ensures (\forall int k; 0 <= k < a.length; a[k] == \old(a[k + \old(m(i))]));
    static void inQuantifiedOld(int[] a, int i) {
        System.out.println("body");
    }
    static void inSetDeclaration(int i) {
        //@ set int g = i;
        //@ check g == i;
        //@ set int h = m(i);
        System.out.println("NOT REACHED");
    }
    //@ assignable a[1/(i+1)]; // not evaluated by RAC
    static void inAssignable(int[] a, int i) {
        System.out.println("body");
    }
    static void inRefining(int[] a, int i) {
        //@ refining
        //@   requires m(i) == i;
        //@   ensures m(i) == i;
        { a[0] = 0; }
        System.out.println("after");
    }
    //@ spec_pure
    static int checked(int i) throws java.io.IOException {
        if (i < 0) throw new java.io.IOException("negative");
        return i;
    }
    //@ requires checked(i) == i;
    static void inChecked(int i) throws java.io.IOException {
        //@ check checked(i) == i;
        System.out.println("body");
    }
    static void callChecked(int i) {
        try {
            inChecked(i);
        } catch (java.io.IOException e) {
            System.out.println("NOT REACHED: handler");
        }
    }
    static class D {
        //@ signals (RuntimeException e) m(i) == i;
        D(int i) { throw new IllegalStateException(); }
    }
    static class C {
        //@ requires m(i) == i;
        //@ ensures m(i) == i;
        C(int i) { System.out.println("C"); }
    }
    static class F {
        //@ ghost int g = m(-1);
    }
    static class S {
        //@ ghost static int g = m(-1);
        static void s() { System.out.println("NOT REACHED"); }
    }
    // The program's handler is only for the program's exceptions
    static void inHandler(int i) {
        try {
            //@ check m(i) == i;
            System.out.println("rest of the try block");
            //@ set m(i);
            System.out.println("NOT REACHED");
        } catch (RuntimeException e) {
            System.out.println("NOT REACHED: handler");
        }
    }
    static void javaCode(int i) {
        try {
            m(i);
        } catch (IllegalArgumentException e) {
            System.out.println("handler");
        }
        m(i);
    }
    // No exception: nothing is reported
    static void ok(int i) {
        //@ ghost final int g = m(i);
        //@ ghost int h;
        //@ set h = m(i) + g;
        //@ check h == 2*i;
        //@ check \old(m(i)) == i;
        //@ loop_invariant m(i) == i && g == i;
        //@ decreases m(i) - k;
        for (int k = 0; k < i; k++) { }
        Runnable r = () -> { /*@ check g == i; */ };
        r.run();
    }

    interface R { void r(int i); }

    static void t(String name, R r) {
        System.out.println("-- " + name);
        try {
            r.r(-1);
            System.out.println("completed");
        } catch (Throwable e) {
            /*@ nullable */ Throwable c = e.getCause();
            System.out.println("threw " + e.getClass().getName() + (c == null ? "" : " from " + c.getClass().getName()));
        }
    }

    public static void main(String... args) {
        int[] a = new int[2];
        t("check", A::inCheck);
        t("assert", A::inAssert);
        t("assume", A::inAssume);
        t("unreachable", A::inUnreachable);
        t("show", A::inShow);
        t("print", A::inPrint);
        t("loop_invariant", A::inInvariant);
        t("decreases", A::inDecreases);
        t("foreach", i -> inForeach(a, i));
        t("ghost", A::inGhost);
        t("final ghost", A::inFinalGhost);
        t("set", A::inSet);
        t("old", A::inOld);
        t("set old", A::inSetOld);
        t("ensures old", A::inEnsuresOld);
        t("guarded old", A::inGuardedOld);
        t("old index", i -> inOldIndex(a, i));
        t("old array", i -> inOldArray(a));
        t("quantified old", i -> inQuantifiedOld(a, i));
        t("set declaration", A::inSetDeclaration);
        t("assignable", i -> inAssignable(a, i));
        t("refining", i -> inRefining(a, i));
        t("checked exception", A::callChecked);
        t("constructor", i -> new C(i));
        t("constructor signals", i -> new D(i));
        t("ghost field", i -> new F());
        t("static ghost field", i -> S.s());
        t("handler", A::inHandler);
        t("java", A::javaCode);
        t("ok", i -> ok(3));
    }
}
