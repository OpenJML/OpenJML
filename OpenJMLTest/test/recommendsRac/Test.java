// RAC of recommends clauses: the method must implement the exception, and a caller must satisfy the predicate.
// Same methods as in recommendsE.
//@ nullable_by_default
public class Test {
    public static int g;

    //@ recommends o != null else NullPointerException;
    public static void okLight(Object o) { if (o == null) throw new NullPointerException(); }
    //@ public behavior
    //@   recommends o != null else NullPointerException;
    //@   ensures true;
    public static void okBehavior(Object o) { if (o == null) throw new NullPointerException(); }
    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   ensures \result == 1;
    public static int okNormal(Object o) { if (o == null) throw new NullPointerException(); return 1; }
    //@ public normal_behavior
    //@   requires i >= 0;
    //@   recommends o != null else NullPointerException;
    //@   recommends i < 10 else ArrayIndexOutOfBoundsException;
    //@   ensures \result == i;
    public static int okTwo(Object o, int i) { if (o == null) throw new NullPointerException(); if (i >= 10) throw new ArrayIndexOutOfBoundsException(); return i; }
    //@ public normal_behavior
    //@   old int k = i + 1;
    //@   recommends o != null else NullPointerException;
    //@   requires i < 100;
    //@   ensures \result == k;
    public static int okOld(Object o, int i) { if (o == null) throw new NullPointerException(); return i + 1; }
    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   {|
    //@     requires i > 0; ensures \result == 1;
    //@   also
    //@     requires i <= 0; ensures \result == 0;
    //@   |}
    public static int okGroup(Object o, int i) { if (o == null) throw new NullPointerException(); return i > 0 ? 1 : 0; }

    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   ensures \result == 0;
    public static int badNoThrow(Object o) { return 0; }
    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   ensures \result == 0;
    public static int badWrongException(Object o) { if (o == null) throw new IllegalArgumentException(); return 0; }
    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   ensures \result == 0;
    public static int badThrowsAlways(Object o) { throw new NullPointerException(); }
    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   recommends i < 10 else ArrayIndexOutOfBoundsException;
    //@   ensures \result == i;
    public static int badMixed(Object o, int i) { if (o == null || i >= 10) throw new NullPointerException(); return i; }
    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   ensures \result == 2;
    public static int badEnsures(Object o) { if (o == null) throw new NullPointerException(); return 1; }

    // GROUPS: the body does not throw, so each must be reported
    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   {| requires i > 0; ensures \result == 1; also requires i <= 0; ensures \result == 0; |}
    public static int badGroupRec(Object o, int i) { return i > 0 ? 1 : 0; }
    //@ public normal_behavior
    //@   requires o != null else NullPointerException;
    //@   {| requires i > 0; ensures \result == 1; also requires i <= 0; ensures \result == 0; |}
    public static int badGroupReqElse(Object o, int i) { return i > 0 ? 1 : 0; }
    // inside a group
    //@ public normal_behavior
    //@   {| requires i > 0; recommends o != null else NullPointerException; ensures \result == 1; also requires i <= 0; ensures \result == 0; |}
    public static int badInGroup(Object o, int i) { return i > 0 ? 1 : 0; }

    // CONSTRUCTORS
    public int f;
    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   ensures f == 1;
    public Test(Object o) { if (o == null) throw new NullPointerException(); f = 1; }
    //@ public normal_behavior
    //@   recommends i > 0 else IllegalArgumentException;
    //@   ensures f == i;
    public Test(int i) { f = i; }    // bad: no exception

    // INHERITANCE
    public static class P {
        //@ public normal_behavior
        //@   recommends o != null else NullPointerException;
        //@   ensures \result == 1;
        public int m(Object o) { if (o == null) throw new NullPointerException(); return 1; }
    }
    public static class Q extends P {
        public int m(Object o) { return 1; }      // bad: inherits the obligation to throw
    }
    public static class R extends P {
        //@ also public normal_behavior
        //@   requires o == null;
        //@   ensures \result == 1;
        public int m(Object o) { return 1; }      // bad: contradicts the inherited case
    }

    static void call(String n, Runnable r) { System.out.println("CALL " + n); try { r.run(); System.out.println("  returned"); } catch (RuntimeException e) { System.out.println("  " + e.getClass().getSimpleName()); } }
    public static void main(String... a) {
        Object o = new Object();
        System.out.println("=== recommends satisfied");
        call("okLight(o)", () -> okLight(o));
        call("okBehavior(o)", () -> okBehavior(o));
        call("okNormal(o)", () -> okNormal(o));
        call("okTwo(o, 1)", () -> okTwo(o, 1));
        call("okOld(o, 1)", () -> okOld(o, 1));
        call("okGroup(o, 1)", () -> okGroup(o, 1));
        call("new Test(o)", () -> new Test(o));
        call("badThrowsAlways(o)", () -> badThrowsAlways(o));
        call("badEnsures(o)", () -> badEnsures(o));
        System.out.println("=== not satisfied: the caller is reported");
        call("okLight(null)", () -> okLight(null));
        call("okBehavior(null)", () -> okBehavior(null));
        call("okNormal(null)", () -> okNormal(null));
        call("okTwo(null, 1)", () -> okTwo(null, 1));
        call("okTwo(o, 10)", () -> okTwo(o, 10));
        call("okOld(null, 1)", () -> okOld(null, 1));
        call("okGroup(null, 1)", () -> okGroup(null, 1));
        call("new Test(null)", () -> new Test(null));
        call("new P().m(null)", () -> new P().m(null));
        System.out.println("=== not satisfied, and the method is wrong: both are reported");
        call("badNoThrow(null)", () -> badNoThrow(null));
        call("badWrongException(null)", () -> badWrongException(null));
        call("badMixed(o, 10)", () -> badMixed(o, 10));
        call("badGroupRec(null, 1)", () -> badGroupRec(null, 1));
        call("badGroupReqElse(null, 1)", () -> badGroupReqElse(null, 1));
        call("badInGroup(null, 1)", () -> badInGroup(null, 1));
        call("new Test(0)", () -> new Test(0));
        call("new Q().m(null)", () -> new Q().m(null));
    }
}
