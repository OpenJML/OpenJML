// recommends clauses: the method must implement the exception, and a caller must satisfy the predicate.
// Methods named bad..., wrong... must be reported, once each; the ok... methods must verify.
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
    //@   assigns g;
    //@   ensures true;
    public static void badAssigns(Object o) { g = 1; if (o == null) throw new NullPointerException(); }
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

    // ASSIGNABLE: g is modified before the exception
    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   assigns g;
    public static void badAssignsRec(Object o) { g = 1; if (o == null) throw new NullPointerException(); }
    //@ public normal_behavior
    //@   requires o != null else NullPointerException;
    //@   assigns g;
    public static void badAssignsReqElse(Object o) { g = 1; if (o == null) throw new NullPointerException(); }
    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   assigns g;
    public static void badAssignsRecBranch(Object o) { if (o == null) { g = 1; throw new NullPointerException(); } g = 2; }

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
    static void wrongInherited(/*@ non_null */ Q q) { q.m(null); }
    static void wrongCtor() { new Test(null); }

    // IN SPECIFICATIONS
    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   ensures \result == 1;
    //@ spec_pure
    public static int pureM(Object o) { if (o == null) throw new NullPointerException(); return 1; }
    static void okSpec(/*@ non_null */ Object o) { /*@ check pureM(o) == 1; */ }
    static void wrongSpec(Object o) { /*@ check pureM(o) == 1; */ }

    // RECURSION: the callee is itself a caller
    //@ public normal_behavior
    //@   recommends i >= 0 else IllegalArgumentException;
    //@   ensures true;
    public static void wrongRecursion(int i) { if (i < 0) throw new IllegalArgumentException(); wrongRecursion(i - 1); }

    // CALLERS
    public static void wrong_callLight() { okLight(null); }
    public static void wrong_callBehavior() { okBehavior(null); }
    public static void wrong_callNormal() { okNormal(null); }
    public static void wrong_callOld() { okOld(null, 3); }
    public static void wrong_callGroup() { okGroup(null, 3); }
    public static void wrong_callSecond(/*@ non_null */ Object o) { okTwo(o, 10); }
    public static void okCalls(/*@ non_null */ Object o) {
        int r = okNormal(o) + okTwo(o, 3) + okOld(o, 3) + okGroup(o, 3);
        //@ check r == 9;
    }
}
