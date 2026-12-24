// An array location whose array is null denotes no locations, as o.f does for a null o (#1257, #1366)
public class TestJava {
    //@ public model \datagroup objectState;
    /*@ spec_public */ private int /*@ nullable */ [] narr;
    //@ maps narr[*] \into objectState;

    //@ public normal_behavior
    //@   assignable objectState;
    public void set(int i, int o) {
        if (narr != null && 0 <= i && i < narr.length) narr[i] = o;
    }

    //@ public normal_behavior
    //@   assignable a[*];
    public static void setAll(int /*@ nullable */ [] a) { if (a != null && a.length > 0) a[0] = 1; }

    //@ public normal_behavior
    //@   requires a == null || 0 <= i < a.length;
    //@   assignable a[i];
    public static void setOne(int /*@ nullable */ [] a, int i) { if (a != null && 0 <= i && i < a.length) a[i] = 1; }

    //@ public normal_behavior
    //@   requires a == null || a.length > 1;
    //@   assignable a[0 .. 1];
    public static void setRange(int /*@ nullable */ [] a) { if (a != null && a.length > 1) a[1] = 1; }

    //@ public normal_behavior
    //@   assignable a[*];
    public static void loop(int /*@ nullable */ [] a, int n) {
        //@ loop_writes i, a[*];
        for (int i = 0; i < n; i++) { if (a != null && a.length > 0) a[0] = i; }
    }

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void havocNull(int /*@ nullable */ [] a) {
        //@ ghost int /*@ nullable */ [] b = null;
        //@ havoc b[*];
    }

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void callerNothing(int[] b) {
        //@ assume b.length > 0;
        int v = b[0];
        setAll(null);                  // assigns nothing
        setOne(null, 5);               // the index is not checked against a null array
        setRange(null);
        //@ check b[0] == v;
    }

    //@ public normal_behavior
    //@   reads a[*];
    //@   ensures \result == (a == null || a.length == 0 ? 0 : a[0]);
    //@ spec_pure
    public static int first(int /*@ nullable */ [] a) { return a == null || a.length == 0 ? 0 : a[0]; }

    public static void callFirst() {
        int z = first(null);
        //@ check z == 0;
    }

    public static void callMaps(TestJava v, int x) {
        v.set(0, x);
    }

    //@ public normal_behavior
    //@   requires a == null || a.length > 0;
    //@   assignable a[*];
    public static void deref(int /*@ nullable */ [] a) { a[0] = 1; } // ERROR: a may be null

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void callerOther(int /*@ nullable */ [] b) {
        setAll(b);                     // ERROR: b may be non-null
    }

    //@ public normal_behavior
    //@   requires a.length > 1;
    //@   assignable a[0];
    public static void wrong(int[] a) { a[1] = 1; } // ERROR: a[1] is not in the frame
}
