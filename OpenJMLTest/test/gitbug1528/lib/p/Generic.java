package p;

import java.util.*;

public class Generic<T extends Comparable<T>> implements Iterable<T> {
    protected List<? super T> list = new ArrayList<>();

    //@ public behavior ensures true;
    public <U extends T> List<U> convert(Map<String, ? extends List<U>> m, U... us) { return new ArrayList<U>(); }

    public Iterator<T> iterator() { return null; }

    //@ ensures \result == 3;
    //@ pure
    public int three() { return 3; }

    public interface Q<Z> {
        //@ ensures \result == 5;
        //@ pure
        default int d() { return 5; }
    }

    public class Inner {
        public int q;
        //@ ensures q == i;
        public Inner(int i) { q = i; }
    }
}
