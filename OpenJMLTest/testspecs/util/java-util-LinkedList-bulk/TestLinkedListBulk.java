import java.util.LinkedList;
import java.util.*;

// Tests of addAll, removeIf; the lists are short because the feasibility checks of longer ones are slow
public class TestLinkedListBulk {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        addAllSize();
        addAllKept();
        addAllAdded();
        addAllEmpty();
        addAllAtSize();
        addAllAtBefore();
        addAllAtInserted();
        addAllAtAfter();
        removeIf();
        wrong_addAll();
        wrong_addAllOrder();
        wrong_removeIf();
        try {
            wrong_index();
        } catch (RuntimeException e) {
            System.out.println("CAUGHT " + e.getClass().getSimpleName());
        }
        spliterators(new LinkedList<String>(List.of("a", "b")));
        System.out.println("DONE");
    }

    public static void addAllSize() {
        LinkedList<Integer> a = new LinkedList<Integer>();
        a.add(1);
        LinkedList<Integer> b = new LinkedList<Integer>();
        b.add(3);
        boolean changed = a.addAll(b);
        //@ check changed && a.size() == 2 && b.size() == 1;
    }

    public static void addAllKept() {
        LinkedList<Integer> a = new LinkedList<Integer>();
        a.add(1);
        LinkedList<Integer> b = new LinkedList<Integer>();
        b.add(3);
        boolean changed = a.addAll(b);
        //@ check a.get(0) == 1;
    }

    public static void addAllAdded() {
        LinkedList<Integer> a = new LinkedList<Integer>();
        a.add(1);
        LinkedList<Integer> b = new LinkedList<Integer>();
        b.add(3);
        boolean changed = a.addAll(b);
        //@ check a.get(1) == 3;
    }

    public static void addAllEmpty() {
        LinkedList<Integer> a = new LinkedList<Integer>();
        a.add(1);
        LinkedList<Integer> b = new LinkedList<Integer>();
        boolean changed = a.addAll(b);
        //@ check !changed && a.size() == 1;
    }

    public static void addAllAtSize() {
        LinkedList<Integer> a = new LinkedList<Integer>();
        a.add(1);
        LinkedList<Integer> b = new LinkedList<Integer>();
        b.add(3);
        boolean changed = a.addAll(1, b);
        //@ check changed && a.size() == 2;
    }

    public static void addAllAtBefore() {
        LinkedList<Integer> a = new LinkedList<Integer>();
        a.add(1);
        LinkedList<Integer> b = new LinkedList<Integer>();
        b.add(3);
        boolean changed = a.addAll(1, b);
        //@ check a.get(0) == 1;
    }

    public static void addAllAtInserted() {
        LinkedList<Integer> a = new LinkedList<Integer>();
        a.add(1);
        LinkedList<Integer> b = new LinkedList<Integer>();
        b.add(3);
        boolean changed = a.addAll(0, b);
        //@ check a.get(0) == 3;
    }

    public static void addAllAtAfter() {
        LinkedList<Integer> a = new LinkedList<Integer>();
        a.add(1);
        LinkedList<Integer> b = new LinkedList<Integer>();
        b.add(3);
        boolean changed = a.addAll(0, b);
        //@ check a.get(1) == 1;
    }

    public static void removeIf() {
        LinkedList<Integer> a = new LinkedList<Integer>();
        a.add(1);
        a.add(2);
        boolean changed = a.removeIf(x -> x == 1);
        //@ check a.size() <= 2;
        //@ check changed <==> a.size() < 2;
    }

    public static void wrong_addAll() {
        LinkedList<Integer> a = new LinkedList<Integer>();
        a.add(1);
        LinkedList<Integer> b = new LinkedList<Integer>();
        b.add(3);
        a.addAll(b);
        //@ check a.size() == 1;
    }

    public static void wrong_addAllOrder() {
        LinkedList<Integer> a = new LinkedList<Integer>();
        a.add(1);
        LinkedList<Integer> b = new LinkedList<Integer>();
        b.add(3);
        a.addAll(0, b);
        //@ check a.get(0) == 1;
    }

    public static void wrong_removeIf() {
        LinkedList<Integer> a = new LinkedList<Integer>();
        a.add(1);
        a.add(2);
        a.removeIf(x -> x == 1);
        //@ check a.size() == 2;
    }

    public static void wrong_index() {
        LinkedList<Integer> a = new LinkedList<Integer>();
        a.add(1);
        LinkedList<Integer> b = new LinkedList<Integer>();
        b.add(3);
        a.addAll(2, b);
    }

    public static void spliterators(LinkedList<String> v) {
        Spliterator<String> s = v.spliterator();
        long n = s.estimateSize();
        //@ check n >= 0;
    }
}
