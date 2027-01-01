import java.util.ArrayDeque;
import java.util.*;

// Tests of addAll, removeIf and clone
public class TestArrayDequeBulk {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        addAll();
        addAllEmpty();
        removeIf();
        cloned();
        wrong_addAll();
        wrong_addAllOrder();
        wrong_removeIf();
        spliterators(new ArrayDeque<String>(List.of("a", "b")));
        spliterators(new HashSet<String>(List.of("a", "b")));
        System.out.println("DONE");
    }

    public static void addAll() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.add(1);
        a.add(2);
        ArrayDeque<Integer> b = new ArrayDeque<Integer>();
        b.add(3);
        boolean changed = a.addAll(b);
        //@ check changed && a.size() == 3 && b.size() == 1;
        //@ check a.getFirst() == 1;
        //@ check a.getLast() == 3;
    }

    public static void addAllEmpty() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.add(1);
        ArrayDeque<Integer> b = new ArrayDeque<Integer>();
        boolean changed = a.addAll(b);
        //@ check a.size() == 1;
    }

    public static void removeIf() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.add(1);
        a.add(2);
        boolean changed = a.removeIf(x -> x == 1);
        //@ check a.size() <= 2;
        //@ check changed <==> a.size() < 2;
    }

    public static void cloned() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.add(1);
        a.add(2);
        ArrayDeque<Integer> c = a.clone();
        //@ check c != a && c.size() == 2;
        //@ check c.getFirst() == 1;
        c.clear();
        //@ check a.size() == 2;
    }

    public static void wrong_addAll() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.add(1);
        a.add(2);
        ArrayDeque<Integer> b = new ArrayDeque<Integer>();
        b.add(3);
        a.addAll(b);
        //@ check a.size() == 2;
    }

    public static void wrong_addAllOrder() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.add(1);
        a.add(2);
        ArrayDeque<Integer> b = new ArrayDeque<Integer>();
        b.add(3);
        a.addAll(b);
        //@ check a.getFirst() == 3;
    }

    public static void wrong_removeIf() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.add(1);
        a.add(2);
        a.removeIf(x -> x == 1);
        //@ check a.size() == 2;
    }

    public static void spliterators(ArrayDeque<String> v) {
        Spliterator<String> s = v.spliterator();
        long n = s.estimateSize();
        //@ check n >= 0;
    }

    public static void spliterators(HashSet<String> v) {
        Spliterator<String> s = v.spliterator();
        long n = s.estimateSize();
        //@ check n >= 0;
    }
}
