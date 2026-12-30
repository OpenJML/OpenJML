import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.LinkedList;
import java.util.List;

// Tests of reversed, whose result is a view of the list or deque
public class TestListReversed {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        linkedOrder();
        linkedViewChange();
        arrayOrder();
        arrayViewChange();
        linkedTwice();
        dequeOrder();
        unchanged();
        cloned();
        wrong_linkedChange();
        wrong_cloneChange();
        wrong_arrayChange();
        wrong_listChange();
        wrong_order();
        System.out.println("DONE");
    }

    public static void linkedOrder() {
        LinkedList<String> a = new LinkedList<String>();
        a.add("a");
        a.add("b");
        LinkedList<String> r = a.reversed();
        //@ check r.size() == 2;
        //@ check r.get(0) == a.get(1);
        //@ check r.get(1) == a.get(0);
    }

    public static void linkedViewChange() {
        LinkedList<String> a = new LinkedList<String>();
        a.add("a");
        LinkedList<String> r = a.reversed();
        r.clear();
        //@ check r.size() == 0;
    }

    public static void arrayOrder() {
        ArrayList<String> a = new ArrayList<String>();
        a.add("a");
        a.add("b");
        List<String> r = a.reversed();
        //@ check r.size() == 2;
        //@ check r.get(0) == a.get(1);
        //@ check r.get(1) == a.get(0);
    }

    public static void arrayViewChange() {
        ArrayList<String> a = new ArrayList<String>();
        a.add("a");
        List<String> r = a.reversed();
        r.clear();
        //@ check r.size() == 0;
    }

    public static void linkedTwice() {
        LinkedList<String> a = new LinkedList<String>();
        a.add("a");
        LinkedList<String> r = a.reversed();
        //@ check r != a;
        LinkedList<String> rr = r.reversed();
        //@ check rr == a;
    }

    public static void dequeOrder() {
        ArrayDeque<String> a = new ArrayDeque<String>();
        a.add("a");
        a.add("b");
        Deque<String> r = a.reversed();
        //@ check r.size() == 2;
        //@ check r.getFirst() == a.getLast();
    }

    public static void unchanged() {
        LinkedList<String> a = new LinkedList<String>();
        a.add("a");
        LinkedList<String> r = a.reversed();
        LinkedList<String> b = new LinkedList<String>();
        b.add("c");
        //@ check a.size() == 1;
    }

    public static void wrong_linkedChange() {
        LinkedList<String> a = new LinkedList<String>();
        a.add("a");
        LinkedList<String> r = a.reversed();
        r.add("b");
        //@ check a.size() == 1;
    }

    public static void wrong_arrayChange() {
        ArrayList<String> a = new ArrayList<String>();
        a.add("a");
        List<String> r = a.reversed();
        r.add("b");
        //@ check a.size() == 1;
    }

    public static void wrong_listChange() {
        LinkedList<String> a = new LinkedList<String>();
        a.add("a");
        LinkedList<String> r = a.reversed();
        a.add("b");
        //@ check r.size() == 1;
    }

    public static void wrong_order() {
        LinkedList<String> a = new LinkedList<String>();
        a.add("a");
        a.add("b");
        LinkedList<String> r = a.reversed();
        //@ check r.get(0) == a.get(0);
    }

    @SuppressWarnings("unchecked")
    public static void cloned() {
        LinkedList<String> a = new LinkedList<String>();
        a.add("a");
        LinkedList<String> c = (LinkedList<String>) a.clone();
        c.add("b");
        //@ check a.size() == 1;
    }

    // The clone of a reversed view is another view of the list
    @SuppressWarnings("unchecked")
    public static void wrong_cloneChange() {
        LinkedList<String> a = new LinkedList<String>();
        a.add("a");
        LinkedList<String> c = (LinkedList<String>) a.reversed().clone();
        c.add("b");
        //@ check a.size() == 1;
    }
}
