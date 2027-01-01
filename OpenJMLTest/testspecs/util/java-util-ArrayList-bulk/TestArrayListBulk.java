import java.util.ArrayList;
import java.util.*;

// Tests of addAll, removeIf
public class TestArrayListBulk {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        addAll();
        addAllEmpty();
        addAllAt();
        removeIf();
        wrong_addAll();
        wrong_addAllOrder();
        wrong_removeIf();
        try {
            wrong_index();
        } catch (RuntimeException e) {
            System.out.println("CAUGHT " + e.getClass().getSimpleName());
        }
        spliterators(new ArrayList<String>(List.of("a", "b")));
        System.out.println("DONE");
    }

    public static void addAll() {
        ArrayList<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        ArrayList<Integer> b = new ArrayList<Integer>();
        b.add(3);
        boolean changed = a.addAll(b);
        //@ check changed && a.size() == 3 && b.size() == 1;
        //@ check a.get(0) == 1;
        //@ check a.get(2) == 3;
    }

    public static void addAllEmpty() {
        ArrayList<Integer> a = new ArrayList<Integer>();
        a.add(1);
        ArrayList<Integer> b = new ArrayList<Integer>();
        boolean changed = a.addAll(b);
        //@ check !changed && a.size() == 1;
    }

    public static void addAllAt() {
        ArrayList<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        ArrayList<Integer> b = new ArrayList<Integer>();
        b.add(3);
        boolean changed = a.addAll(1, b);
        //@ check changed && a.size() == 3;
        //@ check a.get(0) == 1;
        //@ check a.get(1) == 3;
        //@ check a.get(2) == 2;
    }

    public static void removeIf() {
        ArrayList<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        boolean changed = a.removeIf(x -> x == 1);
        //@ check a.size() <= 2;
        //@ check changed <==> a.size() < 2;
    }

    public static void wrong_addAll() {
        ArrayList<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        ArrayList<Integer> b = new ArrayList<Integer>();
        b.add(3);
        a.addAll(b);
        //@ check a.size() == 2;
    }

    public static void wrong_addAllOrder() {
        ArrayList<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        ArrayList<Integer> b = new ArrayList<Integer>();
        b.add(3);
        a.addAll(0, b);
        //@ check a.get(0) == 1;
    }

    public static void wrong_removeIf() {
        ArrayList<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        a.removeIf(x -> x == 1);
        //@ check a.size() == 2;
    }

    public static void wrong_index() {
        ArrayList<Integer> a = new ArrayList<Integer>();
        a.add(1);
        ArrayList<Integer> b = new ArrayList<Integer>();
        b.add(3);
        a.addAll(2, b);
    }

    public static void spliterators(ArrayList<String> v) {
        Spliterator<String> s = v.spliterator();
        long n = s.estimateSize();
        //@ check n >= 0;
    }
}
