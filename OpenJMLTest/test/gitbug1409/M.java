// #1409: a reference read from an array element is null or already allocated, whatever the array.
public class M {
    //@ spec_public
    private /*@ non_null */ Object[] data;

    //@ ensures data == d;
    //@ pure
    public M(Object[] d) { data = d; }

    //@ requires a.length > 0;
    //@ spec_pure
    public static Object paramElement(Object[] a) { return a[0]; }

    //@ requires a.length > 0 && a[0].length > 0;
    //@ spec_pure
    public static Object nested(Object[][] a) { return a[0][0]; }

    //@ requires data.length > 0;
    //@ spec_pure
    public Object fieldElement() { return data[0]; }

    //@ requires m.data.length > 0;
    //@ spec_pure
    public static Object otherFieldElement(M m) { return m.data[0]; }

    // An array of new objects: reported
    //@ spec_pure
    public static Object newElement() {
        Object[] b = { new Object() };
        return b[0];
    }

    // An element is not an object allocated after it was read
    //@ requires a.length > 0 && a[0].length > 0;
    public static void later(Object[][] a) {
        Object e = a[0][0];
        Object n = new Object();
        //@ check n != e;
        //@ check false;   // reported: the assumptions are consistent
    }

    // Reported, though the array is not changed: within the loop an element is known only to be allocated by then, not before the call
    //@ spec_pure
    public static Object otherFieldLoop(M m, Object d) {
        Object[] a = m.data;
        Object r = d;
        //@ loop_invariant 0 <= i <= a.length;
        //@ loop_invariant r == (i == 0 ? d : a[i-1]);
        //@ loop_decreases a.length - i;
        for (int i = 0; i < a.length; i++) r = a[i];
        return r;
    }
}
