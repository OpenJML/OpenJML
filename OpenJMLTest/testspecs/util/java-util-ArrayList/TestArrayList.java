import java.util.ArrayList;
@SuppressWarnings("unchecked")
public class TestArrayList {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc(10);
    }

    public static void esc(int i) {
        ArrayList<Integer> a = new ArrayList<Integer>();
        boolean b1 = a.isEmpty();
        //@ check b1;
        int i1 = a.size();
        //@ check i1 == 0;
        b1 = a.add(1);
        //@ check b1;
        //@ check a.size() == 1;
        //@ check !a.isEmpty();
        a.add(1,2);
        //@ check a.get(1) == 2;
        //@ check a.size() == 2;
        b1 = a.contains(2);
        //@ check b1;
        b1 = a.contains(3);
        //@ check !b1;
        a.set(1,3);
        //@ check a.size() == 2;
        //@ check a.get(1) == 3;
        b1 = a.contains(3);
        //@ check b1;
        b1 = a.contains(2);
        //@ check !b1;
        i1 = a.get(0);
        //@ check i1 == 1;
        i1 = a.indexOf(3);
        //@ check i1 == 1;
        i1 = a.lastIndexOf(1);
        //@ check i1 == 0;
        i1 = a.remove(1);
        //@ check i1 == 3;
        //@ check a.size() == 1;
        //@ check a instanceof Cloneable;
        @SuppressWarnings("unchecked")
        ArrayList<Integer> aa = (ArrayList<Integer>)a.clone();

        a.clear();
        b1 = a.isEmpty();
        //@ check b1;

        // Still to check:
        // addAll, addAll, clone, ensuresCapacity, trimToSize, removeRange, toArray
        // AbstractList: iterator, listIterator, subList, equals, hashCode
        // AbstractCollection: toArray(2 version), containsAll, removeAll, retainAll, toString

        // anything inherited from  Iterable, RandomAccess, Cloneable, Serializable, 
        //@ print "DONE";
    }

}
