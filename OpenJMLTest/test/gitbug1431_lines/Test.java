// More than one of allow, forbid, ignore on a line (#1431): the annotation naming the most specific class applies; for the same
// class, a warning is given and forbid is preferred to allow, and allow to ignore.
// Every wrong_ method must be reported (once); the others must verify. Conflict warnings are given only in the conflict methods.
//@ nullable_by_default
public class Test {

    //@ public normal_behavior
    //@   recommends i >= 0 else IndexOutOfBoundsException;
    //@ pure
    public static void rec(int i) { if (i < 0) throw new IndexOutOfBoundsException(); }

    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   recommends i >= 0 else IllegalArgumentException;
    //@ pure
    public static void two(Object o, int i) {
        if (o == null) throw new NullPointerException();
        if (i < 0) throw new IllegalArgumentException();
    }

    // MOST SPECIFIC
    static void allowSpecific(int i) {
        rec(i); //@ allow IndexOutOfBoundsException; forbid RuntimeException;
    }
    static void allowSpecificOtherOrder(int i) {
        rec(i); //@ forbid RuntimeException; allow IndexOutOfBoundsException;
    }
    static void allowSpecificForbidAll(int i) {
        rec(i); //@ allow IndexOutOfBoundsException; forbid;
    }
    static void wrong_forbidSpecific(int i) {
        rec(i); //@ forbid IndexOutOfBoundsException; allow RuntimeException;
    }
    static void wrong_forbidSpecificAllowAll(int i) {
        rec(i); //@ allow; forbid IndexOutOfBoundsException;
    }
    static void ignoreSpecific(int i) {
        rec(i); //@ ignore IndexOutOfBoundsException; forbid RuntimeException;
        //@ check i >= 0;
    }
    static void wrong_middle(int i) {
        rec(i); //@ allow Exception; forbid RuntimeException; ignore Throwable;
    }
    static void allowSpecificArray(int[] a, int i) {
        if (a != null) { int k = a[i]; } //@ forbid RuntimeException; allow IndexOutOfBoundsException;
    }
    //@ requires i >= 0;
    static void wrong_forbidSpecificArray(int[] a, int i) {
        if (a != null) { int k = a[i]; } //@ allow RuntimeException; forbid IndexOutOfBoundsException;
    }
    static void wrong_forbidSuperclassCaught(int i) {
        try {
            rec(i); //@ forbid RuntimeException;
        } catch (IndexOutOfBoundsException e) { }
    }

    // DIFFERENT EXCEPTIONS
    static void allowBoth(Object o, int i) {
        two(o, i); //@ allow NullPointerException; allow IllegalArgumentException;
    }
    static void wrong_allowOne(Object o, int i) {
        two(o, i); //@ allow NullPointerException; forbid IllegalArgumentException;
    }
    //@ requires i >= 0;
    static void allowOne(Object o, int i) {
        two(o, i); //@ allow NullPointerException; forbid IllegalArgumentException;
    }
    static void allowOneForbidRest(Object o) {
        two(o, 0); //@ allow NullPointerException; forbid;
    }

    // THE SAME EXCEPTION: warnings
    static void wrong_conflictAllowForbid(int i) {
        rec(i); //@ allow IndexOutOfBoundsException; forbid IndexOutOfBoundsException;
    }
    static void wrong_conflictForbidIgnore(int i) {
        rec(i); /*@ forbid IndexOutOfBoundsException; */ //@ ignore IndexOutOfBoundsException;
    }
    //@ normal_behavior
    static void wrong_conflictAllowIgnore(int i) { // allowed, so the exception may escape
        rec(i); //@ ignore IndexOutOfBoundsException; allow IndexOutOfBoundsException;
    }
    static void wrong_conflictSuperclass(int i) {
        rec(i); //@ allow RuntimeException; forbid RuntimeException;
    }
    static void sameTwice(int i) {
        rec(i); //@ allow IndexOutOfBoundsException; allow IndexOutOfBoundsException;
    }
    static void conflictOverridden(int i) { // no warning: a more specific annotation applies
        rec(i); //@ allow RuntimeException; forbid RuntimeException; allow IndexOutOfBoundsException;
    }
}
