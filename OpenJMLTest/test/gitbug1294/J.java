import java.util.ArrayList;

// #1294: an assumed quantified fact about a pure method call is usable for the terms its spec equates the call to.
public class J<E> {
    public void ok(/*@ non_null @*/ ArrayList<E> list, /*@ non_null @*/ E e) {
        //@ assume \forall int i; 0 <= i < list.size(); list.values[i] != null;
        list.add(e);
        //@ assert \forall int i; 0 <= i < list.size(); list.get(i) != null;
    }

    public void viaValues(/*@ non_null @*/ ArrayList<E> list, /*@ non_null @*/ E e) {
        //@ assume \forall int i; 0 <= i < list.size(); list.get(i) != null;
        list.add(e);
        //@ assert \forall int i; 0 <= i < list.size(); list.values[i] != null;
    }

    public void viaGet(/*@ non_null @*/ ArrayList<E> list, /*@ non_null @*/ E e) {
        //@ assume \forall int i; 0 <= i < list.size(); list.get(i) != null;
        list.add(e);
        //@ assert \forall int i; 0 <= i < list.size(); list.get(i) != null;
    }

    public void noHeapChange(/*@ non_null @*/ ArrayList<E> list, int k) {
        //@ assume \forall int i; 0 <= i < list.size(); list.get(i) != null;
        //@ assume 0 <= k < list.size();
        //@ assert list.values[k] != null;
    }

    // An axiom whose call equals a bare variable or a static field gets no extra trigger (not a valid pattern)
    //@ public normal_behavior
    //@   ensures \result == x;
    //@ pure
    public static int id(int x) { return x; }

    public static final int K = 3;

    //@ public normal_behavior
    //@   ensures \result == K;
    //@ pure
    public static int k(int x) { return K; }

    public void bareTerms() {
        //@ assume \forall int i; 0 <= i < 3; id(i) == i && k(i) == 3;
        //@ assert id(2) == 2 && k(5) == 3;
    }

    public void stillUnprovable(/*@ non_null @*/ ArrayList<E> list, int k) {
        //@ assume \forall int i; 0 <= i < list.size() - 1; list.get(i) != null;
        //@ assume 0 <= k < list.size();
        //@ assert list.values[k] != null; // ERROR: k may be the last index
    }
}
