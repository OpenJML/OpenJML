import java.util.ArrayList;
import java.util.List;

// Tests of the methods for the ends of a list (Java 21), and of replaceAll, called through the interface List
public class TestListSequenced {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        ends();
        addEnds();
        removeEnds();
        symbolic(new ArrayList<Integer>(java.util.Arrays.asList(5, 6, 7)), 8);
        empty();
        wrong_getFirst();
        wrong_getLast();
        try {
            wrong_getFirstEmpty();
        } catch (RuntimeException e) {
            System.out.println("CAUGHT " + e.getClass().getSimpleName());
        }
        try {
            wrong_removeLastEmpty();
        } catch (RuntimeException e) {
            System.out.println("CAUGHT " + e.getClass().getSimpleName());
        }
        wrong_addFirst();
        wrong_addLast();
        wrong_removeFirst();
        wrong_removeLast();
        replaceAll();
        wrong_replaceAll();
        System.out.println("DONE");
    }

    public static void ends() {
        List<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        int f = a.getFirst();
        //@ check f == 1;
        int l = a.getLast();
        //@ check l == 2;
        //@ check a.size() == 2;
    }

    public static void addEnds() {
        List<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        a.addFirst(0);
        a.addLast(3);
        //@ check a.size() == 4;
        //@ check a.get(0) == 0;
        //@ check a.get(1) == 1;
        //@ check a.get(2) == 2;
        //@ check a.get(3) == 3;
    }

    public static void removeEnds() {
        List<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        a.add(3);
        int f = a.removeFirst();
        //@ check f == 1;
        int l = a.removeLast();
        //@ check l == 3;
        //@ check a.size() == 1;
        //@ check a.get(0) == 2;
    }

    //@ requires 0 < a.size() < 1000;
    public static void symbolic(List<Integer> a, Integer e) {
        int n = a.size();
        Integer f = a.getFirst();
        a.addFirst(e);
        //@ check a.size() == n + 1;
        //@ check a.getFirst() == e;
        //@ check a.get(1) == f;
        Integer r = a.removeFirst();
        //@ check r == e;
        //@ check a.size() == n && a.getFirst() == f;
    }

    public static void empty() {
        List<Integer> a = new ArrayList<Integer>();
        try {
            a.getFirst();
            //@ unreachable;
        } catch (java.util.NoSuchElementException e) {
        }
        try {
            a.getLast();
            //@ unreachable;
        } catch (java.util.NoSuchElementException e) {
        }
        try {
            a.removeFirst();
            //@ unreachable;
        } catch (java.util.NoSuchElementException e) {
        }
    }

    public static void wrong_getFirst() {
        List<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        int f = a.getFirst();
        //@ check f == 2;
    }

    public static void wrong_getLast() {
        List<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        int l = a.getLast();
        //@ check l == 1;
    }

    public static void wrong_getFirstEmpty() {
        List<Integer> a = new ArrayList<Integer>();
        a.getFirst();
    }

    public static void wrong_removeLastEmpty() {
        List<Integer> a = new ArrayList<Integer>();
        a.removeLast();
    }

    public static void wrong_addFirst() {
        List<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        a.addFirst(0);
        //@ check a.get(0) == 1;
    }

    public static void wrong_addLast() {
        List<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        a.addLast(0);
        //@ check a.size() == 2;
    }

    public static void wrong_removeFirst() {
        List<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        a.removeFirst();
        //@ check a.get(0) == 1;
    }

    public static void wrong_removeLast() {
        List<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        a.removeLast();
        //@ check a.get(0) == 2;
    }

    public static void replaceAll() {
        List<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.replaceAll(x -> x);
        //@ check a.size() == 1;
    }

    public static void wrong_replaceAll() {
        List<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.replaceAll(x -> x);
        //@ check a.size() == 0;
    }
}
