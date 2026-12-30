// A path of a store-ref that dereferences a null reference contributes no location (#1257)
public class TestJava {
    public int f;
    public int g;
    //@ public model \datagroup group;
    public int h; //@ in group;
    public /*@ nullable */ TestJava next;
    public int /*@ nullable */ [] arr;
    public /*@ nullable */ TestJava /*@ nullable */ [] kids;

    // Every reference before the last field may be null

    //@ public normal_behavior
    //@   assignable o.next.f;
    public static void setNextF(/*@ nullable */ TestJava o) { if (o != null && o.next != null) o.next.f = 1; }

    //@ public normal_behavior
    //@   assignable o.next.next.group, o.next.next.f;
    public static void setNext2(/*@ nullable */ TestJava o) {
        if (o != null && o.next != null && o.next.next != null) { o.next.next.h = 1; o.next.next.f = 1; }
    }

    //@ public normal_behavior
    //@   assignable o.next.*;
    public static void setNextAll(/*@ nullable */ TestJava o) { if (o != null && o.next != null) o.next.g = 1; }

    //@ public normal_behavior
    //@   requires o != null && o.arr != null ==> 0 <= i < o.arr.length;
    //@   assignable o.arr[i];
    public static void setArr(/*@ nullable */ TestJava o, int i) { if (o != null && o.arr != null) o.arr[i] = 1; }

    //@ public normal_behavior
    //@   assignable o.arr[*];
    public static void setArrAll(/*@ nullable */ TestJava o) { if (o != null && o.arr != null && o.arr.length > 0) o.arr[0] = 1; }

    //@ public normal_behavior
    //@   requires a != null ==> 0 <= i < a.length;
    //@   assignable a[i].f;
    public static void setElem(/*@ nullable */ TestJava /*@ nullable */ [] a, int i) { if (a != null && a[i] != null) a[i].f = 1; }

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void callNull(TestJava a) {
        int f0 = a.f, g0 = a.g, h0 = a.h;
        setNextF(null);
        setNext2(null);
        setNextAll(null);
        setArr(null, 5);
        setArrAll(null);
        setElem(null, 5);
        //@ check a.f == f0 && a.g == g0 && a.h == h0;
    }

    //@ public normal_behavior
    //@   requires a.next == null && a.arr == null;
    //@   assignable \nothing;
    public static void callNullField(TestJava a) {
        setNextF(a);
        setNext2(a);
        setNextAll(a);
        setArr(a, 5);
        setArrAll(a);
    }

    //@ public normal_behavior
    //@   requires a.next != null;
    //@   assignable a.next.f;
    public static void callNonNull(TestJava a, TestJava b) {
        //@ assume b != a.next;
        int f0 = b.f, g0 = a.next.g;
        setNextF(a);
        //@ check b.f == f0 && a.next.g == g0;
    }

    public static void callMayChange(TestJava a) {
        //@ assume a.next != null;
        int f0 = a.next.f;
        setNextF(a);
        //@ check a.next.f == f0; // ERROR
    }

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void callMaybeNull(TestJava a) {
        setNextF(a); // ERROR: a.next may be non-null
    }

    //@ public normal_behavior
    //@   reads o.next, o.next.f;
    //@   ensures \result == (o == null || o.next == null ? 0 : o.next.f);
    //@ spec_pure
    public static int getNextF(/*@ nullable */ TestJava o) { return o == null || o.next == null ? 0 : o.next.f; }

    //@ public normal_behavior
    //@   reads \nothing;
    //@   ensures \result == 0;
    //@ spec_pure
    public static int readsNothing() { return getNextF(null); }

    //@ public normal_behavior
    //@   assignable o.next.f, o.arr[*];
    public static void loop(/*@ nullable */ TestJava o, int n) {
        //@ loop_writes i, o.next.f, o.arr[*];
        for (int i = 0; i < n; i++) { if (o != null && o.next != null) o.next.f = i; }
    }

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void havocs(TestJava a) {
        //@ ghost nullable TestJava b = null;
        int f0 = a.f;
        //@ havoc b.next.f, b.next.*, b.arr[*], b.arr[3], b.kids[*].f;
        //@ check a.f == f0;
    }

    // Still reported

    //@ public normal_behavior
    //@   assignable o.next.f;
    public static void deref(/*@ nullable */ TestJava o) { o.next.f = 1; } // ERROR: o or o.next may be null

    //@ public normal_behavior
    //@   assignable o.next.f;
    public static void wrong(/*@ nullable */ TestJava o) { if (o != null && o.next != null) o.next.g = 1; } // ERROR: not in the frame

    //@ public normal_behavior
    //@   assignable a[i].f; // ERROR: index
    public static void badIndex(/*@ nullable */ TestJava /*@ nullable */ [] a, int i) {}

    //@ public normal_behavior
    //@   requires a != null ==> a.length > 0;
    //@   assignable a[p.f - p.f]; // ERROR: p may be null, and matters if a is not null
    public static void badIndexValue(int /*@ nullable */ [] a, /*@ nullable */ TestJava p) {}

    //@ public normal_behavior
    //@   requires a == null;
    //@   assignable a[p.f];
    public static void unusedIndexValue(int /*@ nullable */ [] a, /*@ nullable */ TestJava p) {}

    // a[*].f denotes the field f of each non-null element

    //@ public normal_behavior
    //@   assignable a[*].f;
    public static void elems(/*@ nullable */ TestJava /*@ nullable */ [] a) { if (a != null && a.length > 0 && a[0] != null) a[0].f = 1; }

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void elemsNull(TestJava q) {
        int v = q.f;
        elems(null);
        //@ check q.f == v;
    }

    //@ public normal_behavior
    //@   requires a.length == 0;
    //@   assignable \nothing;
    public static void elemsEmpty(/*@ nullable */ TestJava[] a) { elems(a); }

    //@ public normal_behavior
    //@   requires a.length == 2 && a[0] == null && a[1] == null;
    //@   assignable \nothing;
    public static void elemsAllNull(/*@ nullable */ TestJava[] a) { elems(a); }

    //@ public normal_behavior
    //@   requires a.length == 2 && a[0] == null && a[1] != null;
    //@   assignable a[1].f;
    public static void elemsSomeNull(/*@ nullable */ TestJava[] a) { elems(a); }

    //@ public normal_behavior
    //@   requires a.length == 2 && a[0] != null && a[1] != null && a[0] != a[1];
    //@   assignable a[1].f;
    public static void elemsNotAll(/*@ nullable */ TestJava[] a) { elems(a); } // ERROR: a[0].f

    //@ public normal_behavior
    //@   requires b == null || b == a;
    //@   assignable a[*].f;
    public static void elemsNullOrSame(/*@ nullable */ TestJava[] a, /*@ nullable */ TestJava /*@ nullable */ [] b) { elems(b); }

    //@ public normal_behavior
    //@   assignable o.kids[*].f;
    public static void kids(/*@ nullable */ TestJava o) { if (o != null) elems(o.kids); }

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void kidsNull() { kids(null); }

    // m[*][*] with a null array of rows, or null rows

    //@ public normal_behavior
    //@   assignable m[*][*];
    public static void rows(int /*@ nullable */ [] /*@ nullable */ [] m) { if (m != null && m.length > 0 && m[0] != null && m[0].length > 0) m[0][0] = 1; }

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void rowsNull() { rows(null); }

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void rowsMaybeNull(int /*@ nullable */ [] /*@ nullable */ [] m) { rows(m); } // ERROR: m may be non-null
}
