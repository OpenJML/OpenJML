// A frame location whose receiver is null denotes no locations (#1257)
public class TestJava {
    public int f;
    public int g;
    //@ public model \datagroup group;
    public int h; //@ in group;
    public /*@ nullable */ TestJava next;

    //@ public normal_behavior
    //@   assignable o.f;
    public static void setF(/*@ nullable */ TestJava o) { if (o != null) o.f = 1; }

    //@ public normal_behavior
    //@   assignable o.group;
    public static void setGroup(/*@ nullable */ TestJava o) { if (o != null) o.h = 1; }

    //@ public normal_behavior
    //@   assignable o.next.f;
    public static void setNextF(TestJava o) { if (o.next != null) o.next.f = 1; }

    //@ public normal_behavior
    //@   reads this.f, o.f;
    //@   ensures \result == (o != null && o.f == f);
    //@ public model pure boolean sameF(nullable TestJava o);

    //@ public normal_behavior
    //@   reads o.f;
    //@   ensures \result == (o == null ? 0 : o.f);
    //@ spec_pure
    public static int getF(/*@ nullable */ TestJava o) { return o == null ? 0 : o.f; }

    //@ public normal_behavior
    //@   assignable o.f;
    public static void loop(/*@ nullable */ TestJava o, int n) {
        //@ loop_writes i, o.f;
        for (int i = 0; i < n; i++) { if (o != null) o.f = i; }
    }

    //@ public normal_behavior
    //@   assignable o.f;
    public static void wrong(TestJava o) { o.g = 1; } // ERROR: g is not in the frame

    //@ public normal_behavior
    //@   assignable o.f;
    public static void deref(/*@ nullable */ TestJava o) { o.f = 1; } // ERROR: o may be null

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void callerNothing(TestJava a) {
        int v = a.f;
        setF(null);                    // assigns nothing
        //@ check a.f == v;
    }

    //@ public normal_behavior
    //@   assignable a.f;
    public static void callerOther(TestJava a, /*@ nullable */ TestJava b) {
        setF(b);                       // ERROR: b may be a non-null object other than a
    }

    //@ public normal_behavior
    //@   requires b == null || b == a;
    //@   assignable a.f;
    public static void callerNullOrSame(TestJava a, /*@ nullable */ TestJava b) {
        setF(b);
    }

    public static void caller(TestJava a) {
        setF(null);
        int g0 = a.g;
        setF(a);
        //@ check a.g == g0;           // only a.f may change
        //@ check a.sameF(a);
        //@ check !a.sameF(null);
    }
}
