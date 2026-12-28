// allow, forbid, ignore, try-catch and signals_only apply to a call that violates a recommends clause just as they do to
// Java's own checks (#1431). Every wrong_ method must be reported (once); the others must verify.
//@ nullable_by_default
public class Test {
    public int f;
    public static int g;

    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   assignable g;
    //@   ensures g == 1;
    public static void rec(Object o) { if (o == null) throw new NullPointerException(); g = 1; }

    //@ public normal_behavior
    //@   requires a != null;
    //@   recommends 0 <= i < a.length else ArrayIndexOutOfBoundsException;
    //@   ensures \result == a[i];
    //@ pure
    public static int get(int[] a, int i) { if (i < 0 || i >= a.length) throw new ArrayIndexOutOfBoundsException(); return a[i]; }

    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   recommends i >= 0 else IllegalArgumentException;
    //@   ensures \result == i;
    //@ pure
    public static int two(Object o, int i) {
        if (o == null) throw new NullPointerException();
        if (i < 0) throw new IllegalArgumentException();
        return i;
    }

    //@ public normal_behavior
    //@   recommends i >= 0 else java.io.IOException;
    //@ pure
    public static void checked(int i) throws java.io.IOException { if (i < 0) throw new java.io.IOException(); }

    //@ public normal_behavior
    //@   recommends i > 0 else IllegalArgumentException;
    //@   ensures f == i;
    //@ pure
    public Test(int i) { if (i <= 0) throw new IllegalArgumentException(); f = i; }

    // NEITHER ANNOTATED NOR CAUGHT
    static void wrong_plain(Object o) { rec(o); }
    static void wrong_fieldPlain(Test o) { int k = o.f; }

    // ALLOW
    static void allow(Object o) {
        rec(o); //@ allow NullPointerException;
    }
    static void allowSuperclass(int[] a, int i) {
        if (a != null) get(a, i); //@ allow IndexOutOfBoundsException;
    }
    static void allowSuperclassArray(int[] a, int i) {
        if (a != null) { int k = a[i]; } //@ allow IndexOutOfBoundsException;
    }
    static void allowAll(Object o) {
        rec(o); //@ allow;
    }
    static void wrong_allowOther(Object o) {
        rec(o); //@ allow ArithmeticException;
    }
    static void wrong_allowSubclass(int i) {
        two("", i); //@ allow NumberFormatException;
    }
    static void wrong_allowRequires(int[] a) {
        get(a, 0); //@ allow;
    }
    //@ public normal_behavior
    static void wrong_allowNormal(Object o) {
        rec(o); //@ allow NullPointerException;
    }
    static void allowAfter(Object o) {
        rec(o); //@ allow NullPointerException;
        //@ check o != null && g == 1;
    }
    static Test allowNew(int i) {
        return new Test(i); //@ allow IllegalArgumentException;
    }
    static Test wrong_new(int i) {
        return new Test(i);
    }

    // FORBID
    static void wrong_forbid(Object o) {
        try {
            rec(o); //@ forbid NullPointerException;
        } catch (NullPointerException e) {
        }
    }

    // IGNORE
    static void ignore(Object o) {
        rec(o); //@ ignore NullPointerException;
        //@ check o != null && g == 1;
    }
    static void wrong_ignoreAfter(Object o) {
        rec(o); //@ ignore NullPointerException;
        //@ check g == 2;
    }

    // CAUGHT
    static void caught(Object o) {
        try { rec(o); } catch (NullPointerException e) { }
    }
    static void caughtSuperclass(Object o) {
        try { rec(o); } catch (RuntimeException e) { }
    }
    static void caughtUnion(Object o) {
        try { rec(o); } catch (ArithmeticException | NullPointerException e) { }
    }
    static void wrong_caughtOther(Object o) {
        try { rec(o); } catch (ArithmeticException e) { }
    }
    static void wrong_inCatchBlock(Object o) {
        try { g = 0; } catch (NullPointerException e) { } finally { rec(o); }
    }
    static void caughtChecked(int i) {
        try { checked(i); } catch (java.io.IOException e) { }
    }
    //@ requires g == 5;
    static void catchState(Object o) {
        boolean thrown = false;
        try {
            rec(o);
        } catch (NullPointerException e) {
            thrown = true;
            //@ check o == null;
            //@ check g == 5; // the exceptional case assigns nothing
        }
        //@ check thrown == (o == null);
    }
    static void wrong_catchState(Object o) {
        try {
            rec(o);
        } catch (NullPointerException e) {
            //@ check o != null;
        }
    }
    static void wrong_catchReached(Object o) {
        try {
            rec(o);
        } catch (NullPointerException e) {
            //@ unreachable;
        }
    }

    // DECLARED
    //@ signals_only NullPointerException;
    static void declared(Object o) { rec(o); }
    //@ public exceptional_behavior
    //@   requires o == null;
    //@   signals_only NullPointerException;
    //@ also public normal_behavior
    //@   requires o != null;
    static void declaredCases(Object o) { rec(o); }
    //@ signals_only ArithmeticException;
    static void wrong_declaredOther(Object o) { rec(o); }

    // The caller's own recommends clause declares the exception
    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   assignable g;
    //@   ensures g == 1;
    public static void delegate(Object o) { rec(o); }
    //@ public normal_behavior
    //@   recommends o != null else IllegalArgumentException;
    //@   assignable g;
    public static void wrong_delegate(Object o) { rec(o); }

    // SEVERAL RECOMMENDS CLAUSES
    static void twoCaught(Object o, int i) {
        try {
            two(o, i);
            //@ check o != null && i >= 0;
        } catch (NullPointerException e) {
            //@ check o == null;
        } catch (IllegalArgumentException e) {
            //@ check i < 0;
        }
    }
    static void wrong_twoOneCaught(Object o, int i) {
        try { two(o, i); } catch (NullPointerException e) { }
    }
    //@ requires i >= 0;
    static void twoOneCaught(Object o, int i) {
        try { two(o, i); } catch (NullPointerException e) { }
    }
    static void twoOneIgnored(Object o, int i) {
        try {
            two(o, i); //@ ignore IllegalArgumentException;
            //@ check o != null && i >= 0;
        } catch (NullPointerException e) {
            //@ check o == null;
        }
    }
    static void wrong_twoOneIgnored(Object o, int i) {
        two(o, i); //@ ignore IllegalArgumentException;
    }

    // A call in a specification is not affected
    static void wrong_inSpec(int[] a, int i) {
        if (a == null) return;
        //@ check get(a, i) == a[i]; //@ allow;
    }
}
