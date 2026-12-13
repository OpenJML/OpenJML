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

    public void stillUnprovable(/*@ non_null @*/ ArrayList<E> list, int k) {
        //@ assume \forall int i; 0 <= i < list.size() - 1; list.get(i) != null;
        //@ assume 0 <= k < list.size();
        //@ assert list.values[k] != null; // ERROR: k may be the last index
    }
}
