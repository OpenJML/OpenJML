import java.util.ArrayList;
import java.util.List;

// An explicit nullable on a type-variable formal is honored, and a list may hold null (#1340)
public class A<E> {
    public void addNull() {
        ArrayList<E> list = new ArrayList<E>();
        list.add(null);
        //@ assert list.size() == 1;
    }

    public void addNullable(/*@ nullable */ E e) {
        List<E> list = new ArrayList<E>();
        list.add(e);
        //@ assert list.contains(e);
    }

    //@ requires a.length < 100;
    public void addAll(E[] a) {
        ArrayList<E> list = new ArrayList<E>();
        //@ loop_invariant list.size() == \count;
        //@ loop_writes list.values;
        //@ loop_decreases a.length - \count;
        for (E e : a) list.add(e);
    }
}
