import java.util.ArrayList;
import java.util.List;
import org.jmlspecs.annotation.Nullable;

// Element nullity follows the type argument, in parameters, in returns and inside the callee's specs (#1340)
public class A<E> {
    public void nullableAdd() {
        ArrayList<@Nullable Integer> list = new ArrayList<@Nullable Integer>();
        list.add(null);
        //@ check list.size() == 1 && list.get(0) == null;
    }

    public void nullableSet() {
        ArrayList<@Nullable Integer> list = new ArrayList<@Nullable Integer>();
        list.add(5);
        list.set(0, null);
        //@ check list.get(0) == null;
    }

    public void nullableGet(List<@Nullable Integer> list) {
        if (list.size() > 0) {
            @Nullable Integer i = list.get(0);
            int k = i.intValue(); // ERROR - the element may be null
        }
    }

    public void nonnullGet(List<Integer> list) {
        if (list.size() > 0) {
            Integer i = list.get(0);
            int k = i.intValue();
        }
    }

    public void nonnullAdd() {
        ArrayList<Integer> list = new ArrayList<Integer>();
        list.add(null); // ERROR - Integer elements are non-null
    }

    public void nonnullSet() {
        ArrayList<Integer> list = new ArrayList<Integer>();
        list.add(5);
        list.set(0, null); // ERROR - Integer elements are non-null
    }

    public void queries() {
        ArrayList<Integer> list = new ArrayList<Integer>();
        list.add(5);
        //@ check !list.contains(null);
        //@ check list.indexOf(null) == -1;
    }

    public void typeVariable(E e) {
        List<E> list = new ArrayList<E>();
        list.add(e);
        //@ check list.contains(e);
    }

    public void typeVariableNull() {
        ArrayList<E> list = new ArrayList<E>();
        list.add(null); // ERROR - E is non-null by default
    }

    //@ requires a.length < 100 && \nonnullelements(a);
    public void addAll(E[] a) {
        ArrayList<E> list = new ArrayList<E>();
        //@ loop_invariant list.size() == \count;
        //@ loop_writes list.values;
        //@ loop_decreases a.length - \count;
        for (E e : a) list.add(e);
    }
}
