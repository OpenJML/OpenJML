import java.util.ArrayList;
import java.util.List;

// Tests of List.of and List.copyOf
public class TestListOf {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        small();
        medium();
        large();
        array(new String[] {"a", "b", "c"});
        symbolic("x", "y");
        copy();
        nullElement(null);
        containsNull();
        wrong_empty();
        wrong_of1();
        wrong_of2();
        wrong_of3();
        wrong_array(new String[] {"a", "b", "c"});
        try {
            wrong_null(null);
        } catch (RuntimeException e) {
            System.out.println("CAUGHT " + e.getClass().getSimpleName());
        }
        wrong_copy();
        System.out.println("DONE");
    }

    public static void empty() {
        List<Integer> a = List.of();
        //@ check a.isEmpty();
    }

    public static void small() {
        List<Integer> a = List.of(1);
        //@ check a.size() == 1 && a.get(0) == 1;
        a = List.of(1, 2);
        //@ check a.size() == 2 && a.get(0) == 1 && a.get(1) == 2;
        a = List.of(1, 1, 3);
        //@ check a.size() == 3 && a.get(1) == 1 && a.get(2) == 3;
    }

    public static void medium() {
        List<Integer> a = List.of(1, 2, 3, 4);
        //@ check a.size() == 4 && a.get(3) == 4;
        a = List.of(1, 2, 3, 4, 5);
        //@ check a.size() == 5 && a.get(4) == 5;
        a = List.of(1, 2, 3, 4, 5, 6);
        //@ check a.size() == 6 && a.get(5) == 6;
        a = List.of(1, 2, 3, 4, 5, 6, 7);
        //@ check a.size() == 7 && a.get(6) == 7;
    }

    public static void large() {
        List<Integer> a = List.of(1, 2, 3, 4, 5, 6, 7, 8);
        //@ check a.size() == 8 && a.get(7) == 8;
        a = List.of(1, 2, 3, 4, 5, 6, 7, 8, 9);
        //@ check a.size() == 9 && a.get(8) == 9;
        a = List.of(1, 2, 3, 4, 5, 6, 7, 8, 9, 10);
        //@ check a.size() == 10 && a.get(0) == 1 && a.get(9) == 10;
    }

    //@ requires s.length > 1;
    public static void array(String[] s) {
        List<String> a = List.of(s);
        //@ check a.size() == s.length;
        //@ check a.get(1) == s[1];
    }

    public static void symbolic(String s, String t) {
        List<String> a = List.of(s, t);
        //@ check a.getFirst() == s && a.getLast() == t;
        boolean b = a.contains(s);
        //@ check b;
    }

    public static void copy() {
        ArrayList<Integer> a = new ArrayList<Integer>();
        a.add(1);
        a.add(2);
        List<Integer> c = List.copyOf(a);
        //@ check c.size() == 2 && c.get(0) == 1 && c.get(1) == 2;
        a.add(3);
        //@ check c.size() == 2;
    }

    //@ requires s == null;
    public static void nullElement(/*@ nullable */ String s) {
        try {
            List.of("a", s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void containsNull() {
        List<String> a = List.of("a");
        try {
            a.contains(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void wrong_empty() {
        List<Integer> a = List.of();
        //@ check a.size() == 1;
    }

    public static void wrong_of1() {
        List<Integer> a = List.of(1);
        //@ check a.get(0) == 2;
    }

    public static void wrong_of2() {
        List<Integer> a = List.of(1, 2);
        //@ check a.get(1) == 1;
    }

    public static void wrong_of3() {
        List<Integer> a = List.of(1, 1, 3); // equal elements are kept
        //@ check a.size() == 2;
    }

    //@ requires s.length > 1;
    public static void wrong_array(String[] s) {
        List<String> a = List.of(s);
        //@ check a.get(0) == s[1];
    }

    public static void wrong_null(/*@ nullable */ String s) {
        List.of("a", s);
    }

    public static void wrong_copy() {
        ArrayList<Integer> a = new ArrayList<Integer>();
        a.add(1);
        List<Integer> c = List.copyOf(a);
        //@ check c.isEmpty();
    }
}
