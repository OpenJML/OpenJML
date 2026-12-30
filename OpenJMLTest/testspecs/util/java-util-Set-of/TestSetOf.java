import java.util.ArrayList;
import java.util.Set;

// Tests of of and copyOf
public class TestSetOf {
    enum Color { RED, GREEN }

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        one();
        twoStrings();
        twoIntegers();
        twoEnums();
        threeStrings();
        symbolic("a", "b");
        duplicate();
        duplicateArray();
        array();
        nullQuery();
        copy();
        nullAfterDuplicate();
        nullBeforeDuplicate();
        try {
            wrong_duplicate();
        } catch (RuntimeException e) {
            System.out.println("CAUGHT " + e.getClass().getSimpleName());
        }
        try {
            wrong_null();
        } catch (RuntimeException e) {
            System.out.println("CAUGHT " + e.getClass().getSimpleName());
        }
        wrong_size();
        System.out.println("DONE");
    }

    public static void empty() {
        Set<String> s = Set.of();
        //@ check s.size() == 0 && s.isEmpty();
    }

    public static void one() {
        Set<String> s = Set.of("a");
        //@ check s.size() == 1;
        //@ check s.contains("a");
    }

    public static void twoStrings() {
        Set<String> s = Set.of("a", "b");
        //@ check s.size() == 2;
        //@ check s.contains("a");
        //@ check s.contains("b");
    }

    public static void twoIntegers() {
        Set<Integer> s = Set.of(1, 2);
        //@ check s.size() == 2;
    }

    public static void twoEnums() {
        Set<Color> s = Set.of(Color.RED, Color.GREEN);
        //@ check s.size() == 2;
    }

    public static void threeStrings() {
        Set<String> s = Set.of("a", "b", "c");
        //@ check s.size() == 3;
        //@ check s.contains("c");
    }

    //-RAC@ requires !java.util.Objects.isEqualTo(x, y);
    public static void symbolic(String x, String y) {
        Set<String> s = Set.of(x, y);
        //@ check s.contains(y);
    }

    public static void duplicate() {
        try {
            Set<String> s = Set.of("a", "a");
            //@ unreachable;
        } catch (IllegalArgumentException e) {
            System.out.println("duplicate");
        }
    }

    public static void duplicateArray() {
        String[] a = { "a", "b", "a" };
        try {
            Set<String> s = Set.of(a);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
            System.out.println("duplicate in array");
        }
    }

    public static void array() {
        String[] a = { "a", "b" };
        Set<String> s = Set.of(a);
        //@ check s.size() == 2;
        //@ check s.contains(a[1]);
    }

    public static void nullQuery() {
        Set<String> s = Set.of("a");
        try {
            boolean b = s.contains(null);
            //@ unreachable;
        } catch (NullPointerException e) {
            System.out.println("null query");
        }
    }

    public static void copy() {
        ArrayList<String> a = new ArrayList<String>();
        a.add("a");
        a.add("a");
        Set<String> s = Set.copyOf(a);
        //@ check 1 <= s.size() <= 2;
        //@ check s.contains("a");
    }

    public static void nullAfterDuplicate() {
        try {
            Set<String> s = Set.of("a", "a", null);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
            System.out.println("duplicate before null");
        } catch (NullPointerException e) {
            //@ unreachable;
        }
    }

    public static void nullBeforeDuplicate() {
        try {
            Set<String> s = Set.of("a", null, "a");
            //@ unreachable;
        } catch (IllegalArgumentException e) {
            //@ unreachable;
        } catch (NullPointerException e) {
            System.out.println("null before duplicate");
        }
    }

    //@ public normal_behavior
    //@   ensures true;
    public static void wrong_duplicate() {
        Set<String> s = Set.of("a", "a");
    }

    public static void wrong_null() {
        Set<String> s = Set.of("a", null);
    }

    public static void wrong_size() {
        Set<String> s = Set.of("a", "b");
        //@ check s.size() == 1;
    }
}
