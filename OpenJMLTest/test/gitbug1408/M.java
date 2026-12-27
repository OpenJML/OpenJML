// #1408: a reference given an arbitrary value (a local assigned in a loop, or a havoc statement) is null or allocated by
// then. So an invariant !\fresh(r) shows that r is not a new object. But an earlier iteration may have allocated it.
public class M {
    public /*@ nullable */ M next;

    // No invariant about r: reported
    //@ spec_pure
    public static Object noInvariant(Object[] a, Object d) {
        Object r = d;
        //@ loop_invariant 0 <= i <= a.length;
        //@ loop_decreases a.length - i;
        for (int i = 0; i < a.length; i++) r = a[i];
        return r;
    }

    //@ spec_pure
    public static Object invariant(Object[] a, Object d) {
        Object r = d;
        //@ loop_invariant 0 <= i <= a.length;
        //@ loop_invariant !\fresh(r);
        //@ loop_decreases a.length - i;
        for (int i = 0; i < a.length; i++) r = a[i];
        //@ assert !\fresh(r);
        return r;
    }

    //@ spec_pure
    public static Object invariantWrites(Object[] a, Object d) {
        Object r = d;
        //@ loop_invariant 0 <= i <= a.length;
        //@ loop_invariant !\fresh(r);
        //@ loop_writes i, r;
        //@ loop_decreases a.length - i;
        for (int i = 0; i < a.length; i++) r = a[i];
        return r;
    }

    // The relation of r to the existing objects also shows it
    //@ spec_pure
    public static Object member(Object[] a, Object d) {
        Object r = d;
        //@ loop_invariant 0 <= i <= a.length;
        //@ loop_invariant r == d || (\exists int j; 0 <= j < i; r == a[j]);
        //@ loop_decreases a.length - i;
        for (int i = 0; i < a.length; i++) r = a[i];
        return r;
    }

    //@ spec_pure
    public static Object whileLoop(Object[] a, Object d) {
        Object r = d;
        int i = 0;
        //@ loop_invariant 0 <= i <= a.length;
        //@ loop_invariant !\fresh(r);
        //@ loop_decreases a.length - i;
        while (i < a.length) { r = a[i]; i++; }
        return r;
    }

    //@ spec_pure
    public static Object forEach(Object[] a, Object d) {
        Object r = d;
        //@ loop_invariant !\fresh(r);
        for (Object o: a) r = o;
        return r;
    }

    // The loop allocates: reported
    //@ spec_pure
    public static Object allocates(Object[] a, Object d) {
        Object r = d;
        //@ loop_invariant 0 <= i <= a.length;
        //@ loop_decreases a.length - i;
        for (int i = 0; i < a.length; i++) r = new Object();
        return r;
    }

    // The loop allocates: the invariant is reported
    //@ spec_pure
    public static Object allocatesInvariant(Object[] a, Object d) {
        Object r = d;
        //@ loop_invariant 0 <= i <= a.length;
        //@ loop_invariant !\fresh(r);
        //@ loop_decreases a.length - i;
        for (int i = 0; i < a.length; i++) r = new Object();
        return r;
    }

    // The object of an earlier iteration is fresh, and is not an object allocated later
    //@ requires n > 0;
    public static void later(int n) {
        Object r = new Object();
        //@ loop_invariant 0 <= i <= n;
        //@ loop_invariant r != null && \fresh(r);
        //@ loop_decreases n - i;
        for (int i = 0; i < n; i++) {
            Object s = new Object();
            //@ assert s != r;
            r = s;
        }
        Object t = new Object();
        //@ assert t != r;
        //@ check false;   // reported: the assumptions are consistent
    }

    // A havoc statement: may give a new object of this method, but not one allocated later
    public static void havoc(Object p) {
        Object r = p;
        //@ havoc r;
        Object s = new Object();
        //@ check s != r;
        //@ check !\fresh(r);   // reported
    }

    // A field read in the loop: reported, since a pre-state object is not known to have kept its fields
    //@ requires n >= 0;
    //@ spec_pure
    public /*@ nullable */ M nth(int n) {
        /*@ nullable */ M o = this;
        //@ loop_invariant 0 <= i <= n;
        //@ loop_invariant !\fresh(o);
        //@ loop_decreases n - i;
        for (int i = 0; i < n && o != null; i++) o = o.next;
        return o;
    }
}
