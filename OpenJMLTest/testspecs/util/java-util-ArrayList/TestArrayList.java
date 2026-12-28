import org.jmlspecs.annotation.Nullable;
import java.util.ArrayList;
@SuppressWarnings("unchecked")
public class TestArrayList {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc(10);
        nulls1();
        wrong_nulls1_1();
        wrong_nulls1_2();
        wrong_nulls1_3();
        wrong_nulls1_4();
        wrong_nulls1_5();
        wrong_nulls1_6();
        nulls2();
        wrong_nulls2_1();
        wrong_nulls2_2();
        wrong_nulls2_3();
        wrong_nulls2_4();
        nulls3();
        wrong_nulls3_1();
        wrong_nulls3_2();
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

    // A collection whose type argument is @Nullable holds null (#1340)
    public static void nulls1() {
        ArrayList<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        //@ check b;
        //@ check a.size() == 1;
        //@ check a.get(0) == null;
        b = a.contains(null);
        //@ check b;
        int k = a.indexOf(null);
        //@ check k == 0;
        k = a.lastIndexOf(null);
        //@ check k == 0;
    }

    public static void wrong_nulls1_1() {
        ArrayList<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        //@ check !(b);
    }

    public static void wrong_nulls1_2() {
        ArrayList<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        //@ check !(a.size() == 1);
    }

    public static void wrong_nulls1_3() {
        ArrayList<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        //@ check !(a.get(0) == null);
    }

    public static void wrong_nulls1_4() {
        ArrayList<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        b = a.contains(null);
        //@ check !(b);
    }

    public static void wrong_nulls1_5() {
        ArrayList<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        b = a.contains(null);
        int k = a.indexOf(null);
        //@ check !(k == 0);
    }

    public static void wrong_nulls1_6() {
        ArrayList<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        b = a.contains(null);
        int k = a.indexOf(null);
        k = a.lastIndexOf(null);
        //@ check !(k == 0);
    }

    public static void nulls2() {
        ArrayList<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        a.add(5);
        a.add(0, null);
        //@ check a.size() == 2;
        //@ check a.get(0) == null;
        @Nullable Integer old = a.set(1, null);
        //@ check old == 5;
        //@ check a.get(1) == null;
    }

    public static void wrong_nulls2_1() {
        ArrayList<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        a.add(5);
        a.add(0, null);
        //@ check !(a.size() == 2);
    }

    public static void wrong_nulls2_2() {
        ArrayList<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        a.add(5);
        a.add(0, null);
        //@ check !(a.get(0) == null);
    }

    public static void wrong_nulls2_3() {
        ArrayList<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        a.add(5);
        a.add(0, null);
        @Nullable Integer old = a.set(1, null);
        //@ check !(old == 5);
    }

    public static void wrong_nulls2_4() {
        ArrayList<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        a.add(5);
        a.add(0, null);
        @Nullable Integer old = a.set(1, null);
        //@ check !(a.get(1) == null);
    }

    public static void nulls3() {
        ArrayList<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        a.add(null);
        boolean b = a.remove(null);
        //@ check b;
        //@ check a.size() == 0;
    }

    public static void wrong_nulls3_1() {
        ArrayList<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        a.add(null);
        boolean b = a.remove(null);
        //@ check !(b);
    }

    public static void wrong_nulls3_2() {
        ArrayList<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        a.add(null);
        boolean b = a.remove(null);
        //@ check !(a.size() == 0);
    }
}
