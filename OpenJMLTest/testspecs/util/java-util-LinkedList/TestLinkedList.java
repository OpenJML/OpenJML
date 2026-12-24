import org.jmlspecs.annotation.Nullable;
import java.util.LinkedList;

// A collection whose type argument is @Nullable holds null (#1340)
public class TestLinkedList {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        nulls1();
        wrong_nulls1();
        nulls2();
        wrong_nulls2();
        nulls3();
        wrong_nulls3();
    }

    public static void nulls1() {
        LinkedList<@Nullable Integer> a = new LinkedList<@Nullable Integer>();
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

    public static void wrong_nulls1() {
        LinkedList<@Nullable Integer> a = new LinkedList<@Nullable Integer>();
        boolean b = a.add(null);
        //@ check !(b);
        //@ check !(a.size() == 1);
        //@ check !(a.get(0) == null);
        b = a.contains(null);
        //@ check !(b);
        int k = a.indexOf(null);
        //@ check !(k == 0);
        k = a.lastIndexOf(null);
        //@ check !(k == 0);
    }

    public static void nulls2() {
        LinkedList<@Nullable Integer> a = new LinkedList<@Nullable Integer>();
        a.add(5);
        a.add(0, null);
        //@ check a.size() == 2;
        //@ check a.get(0) == null;
        @Nullable Integer old = a.set(1, null);
        //@ check old == 5;
        //@ check a.get(1) == null;
    }

    public static void wrong_nulls2() {
        LinkedList<@Nullable Integer> a = new LinkedList<@Nullable Integer>();
        a.add(5);
        a.add(0, null);
        //@ check !(a.size() == 2);
        //@ check !(a.get(0) == null);
        @Nullable Integer old = a.set(1, null);
        //@ check !(old == 5);
        //@ check !(a.get(1) == null);
    }

    public static void nulls3() {
        LinkedList<@Nullable Integer> a = new LinkedList<@Nullable Integer>();
        a.add(null);
        boolean b = a.remove(null);
        //@ check b;
        //@ check a.size() == 0;
    }

    public static void wrong_nulls3() {
        LinkedList<@Nullable Integer> a = new LinkedList<@Nullable Integer>();
        a.add(null);
        boolean b = a.remove(null);
        //@ check !(b);
        //@ check !(a.size() == 0);
    }
}
