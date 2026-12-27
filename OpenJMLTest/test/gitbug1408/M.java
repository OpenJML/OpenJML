// #1408: a spec_pure method that returns a local assigned in a loop needs a loop invariant that relates the local to
// objects that existed before the call. After the loop only the invariants say what the local's value is.
public class M {
    // No invariant about r: reported
    //@ spec_pure
    public static Object last(Object[] a, Object d) {
        Object r = d;
        //@ loop_invariant 0 <= i <= a.length;
        //@ loop_assigns i, r;
        //@ loop_decreases a.length - i;
        for (int i = 0; i < a.length; i++) r = a[i];
        return r;
    }

    // The invariant does not say which objects r may be: reported
    //@ spec_pure
    public static Object last2(Object[] a, Object d) {
        Object r = d;
        //@ loop_invariant 0 <= i <= a.length;
        //@ loop_invariant !\fresh(r);
        //@ loop_assigns i, r;
        //@ loop_decreases a.length - i;
        for (int i = 0; i < a.length; i++) r = a[i];
        return r;
    }

    // r is d or an element of a, which existed before the call
    //@ spec_pure
    public static Object last3(Object[] a, Object d) {
        Object r = d;
        //@ loop_invariant 0 <= i <= a.length;
        //@ loop_invariant r == d || (\exists int j; 0 <= j < i; r == a[j]);
        //@ loop_assigns i, r;
        //@ loop_decreases a.length - i;
        for (int i = 0; i < a.length; i++) r = a[i];
        return r;
    }

    // The loop allocates: the invariant is reported
    //@ spec_pure
    public static Object last3new(Object[] a, Object d) {
        Object r = d;
        //@ loop_invariant 0 <= i <= a.length;
        //@ loop_invariant r == d || (\exists int j; 0 <= j < i; r == a[j]);
        //@ loop_assigns i, r;
        //@ loop_decreases a.length - i;
        for (int i = 0; i < a.length; i++) r = new Object();
        return r;
    }
}
