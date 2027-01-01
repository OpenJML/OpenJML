// Store-refs with an array range or a null receiver in frames (#1569)
public class TestJava {
    static class Q {
        public int f;
        public int g;
        //@ public model \datagroup group;
        public int h; //@ in group;
    }

    // 1. a[lo .. hi].f: the field f of the elements in the range

    //@ public normal_behavior
    //@   requires a.length == 3;
    //@   assignable a[0 .. 1].f;
    public static void set(Q[] a) { a[0].f = 1; a[1].f = 2; }

    //@ public normal_behavior
    //@   requires a.length == 3 && a[2] != a[0] && a[2] != a[1];
    //@   assignable a[0 .. 1].f;
    public static void setOutside(Q[] a) { a[2].f = 1; } // ERROR

    //@ public normal_behavior
    //@   requires 0 < n <= a.length;
    //@   assignable a[n - 1 ..].f, a[0 .. n - 1].group;
    public static void setOpen(Q[] a, int n) { a[a.length - 1].f = 1; a[0].h = 1; }

    //@ public normal_behavior
    //@   requires a.length == 3 && a[2] != a[0] && a[2] != a[1];
    //@   assignable a[0 .. 1].f;
    public static void call(Q[] a) {
        int f2 = a[2].f, g0 = a[0].g;
        set(a);
        //@ check a[2].f == f2 && a[0].g == g0;
    }

    public static void callChanges(Q[] a) {
        //@ assume a.length == 3;
        int f1 = a[1].f;
        set(a);
        //@ check a[1].f == f1; // ERROR
    }

    //@ public normal_behavior
    //@   requires a.length == 3;
    //@   assignable a[*].f;
    public static void callInAll(Q[] a) { set(a); }

    //@ public normal_behavior
    //@   requires a.length == 3 && a[0] != a[1];
    //@   assignable a[1 .. 2].f;
    public static void callInOther(Q[] a) { set(a); } // ERROR: a[0].f

    //@ public normal_behavior
    //@   requires a != null ==> a.length > 1;
    //@   assignable a[0 .. 1].f;
    public static void nullable(/*@ nullable */ Q /*@ nullable */ [] a) { if (a != null && a[1] != null) a[1].f = 1; }

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void callNull() { nullable(null); }

    //@ public normal_behavior
    //@   assignable a[0 .. 1].f; // ERROR: index
    public static void badRange(Q[] a) { }

    //@ public normal_behavior
    //@   requires a.length == 3;
    //@   reads a[*], a[0 .. 1].f;
    //@   ensures \result == a[0].f + a[1].f;
    //@ model public static pure \bigint sum(Q[] a);

    public static void reads(Q[] a) {
        //@ assume a.length == 3 && a[2] != a[0] && a[2] != a[1];
        //@ ghost \bigint s = sum(a);
        a[2].f = 7;
        //@ check sum(a) == s;
    }

    public static void readsChanged(Q[] a) {
        //@ assume a.length == 3 && a[1] != a[0];
        //@ ghost \bigint s = sum(a);
        a[1].f = a[1].f == 0 ? 1 : 0;
        //@ check sum(a) == s; // ERROR
    }

    public static void havoc(Q[] a) {
        //@ assume a.length == 3 && a[2] != a[0] && a[2] != a[1];
        int f2 = a[2].f, f0 = a[0].f;
        //@ havoc a[0 .. 1].f;
        //@ check a[2].f == f2;
        //@ check a[0].f == f0; // ERROR
    }

    public static void loop(Q[] a) {
        //@ assume a.length == 3 && a[2] != a[0] && a[2] != a[1];
        int f2 = a[2].f;
        //@ loop_invariant 0 <= i <= 2;
        //@ loop_writes i, a[0 .. 1].f;
        for (int i = 0; i < 2; i++) a[i].f = i;
        //@ check a[2].f == f2;
    }

    public static void loopOutside(Q[] a) {
        //@ assume a.length == 3 && a[2] != a[0] && a[2] != a[1];
        //@ loop_invariant 0 <= i <= 3;
        //@ loop_writes i, a[0 .. 1].f;
        for (int i = 0; i < 3; i++) a[i].f = i; // ERROR
    }

    // 2. null receivers in a reads clause and in a frame denote no locations, so do not overlap

    //@ public normal_behavior
    //@   reads o.f;
    //@ pure
    //@ skipesc
    public static int query(/*@ nullable */ Q o) { return o == null ? 0 : o.f; }

    //@ public normal_behavior
    //@   assignable o.f;
    public static void change(/*@ nullable */ Q o) { if (o != null) o.f = 1; }

    public static void bothNull() {
        int k = query(null);
        change(null);
        //@ check query(null) == k;
    }

    public static void maybeSame(Q o) {
        int k = query(o);
        change(o);
        //@ check query(o) == k; // ERROR
    }

    //@ public normal_behavior
    //@   assignable a[*].f;
    public static void changeAll(/*@ nullable */ Q /*@ nullable */ [] a) { if (a != null && a.length > 0 && a[0] != null) a[0].f = 1; }

    public static void nullElement(/*@ nullable */ Q[] a) {
        //@ assume a.length == 1 && a[0] == null;
        int k = query(null);
        changeAll(a);
        //@ check query(null) == k;
    }

    //@ public normal_behavior
    //@   reads a[*];
    //@ pure
    //@ skipesc
    public static int queryArray(int /*@ nullable */ [] a) { return a == null || a.length == 0 ? 0 : a[0]; }

    //@ public normal_behavior
    //@   assignable a[*];
    public static void changeArray(int /*@ nullable */ [] a) { if (a != null && a.length > 0) a[0] = 1; }

    public static void nullArrays() {
        int k = queryArray(null);
        changeArray(null);
        //@ check queryArray(null) == k;
    }

    // 3. the elements of an array that are new since the start of the method may be changed

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void newElements() {
        Q[] a = { new Q(), new Q() };
        changeAll(a);
    }

    //@ public normal_behavior
    //@   assignable q.f;
    public static void oneNew(Q q) {
        Q[] a = { new Q(), q };
        changeAll(a);
    }

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void oldElement(Q q) {
        Q[] a = { new Q(), q };
        changeAll(a); // ERROR: q.f
    }

    // A new element may hold an object that is not new, whose fields are in the element's group
    static class Holder {
        //@ public model \datagroup held;
        public final Q q; //@ maps q.f \into held;
        //@ public normal_behavior
        //@   ensures this.q == q;
        //@ pure
        public Holder(Q q) { this.q = q; }
    }

    //@ public normal_behavior
    //@   assignable a[*].held;
    //@ skipesc
    public static void changeHeld(Holder[] a) { for (Holder h: a) h.q.f = 1; }

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void newHolder(Q q) {
        Holder[] a = { new Holder(q) };
        changeHeld(a); // ERROR: q.f
    }
}
