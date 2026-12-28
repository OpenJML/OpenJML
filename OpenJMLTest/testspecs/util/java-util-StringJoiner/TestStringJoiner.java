import java.util.StringJoiner;

public class TestStringJoiner {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        wrong_empty_1();
        wrong_empty_2();
        wrong_empty_3();
        wrong_empty_4();
        wrong_empty_5();
        adding();
        wrong_adding_1();
        wrong_adding_2();
        wrong_adding_3();
        nulls();
        System.out.println("DONE");
    }

    public static void empty() {
        StringJoiner j = new StringJoiner(",", "[", "]");
        //@ check j.length() == 2;
        String s = j.toString();
        //@ check s.equals("[]");
        StringJoiner k = j.setEmptyValue("EMPTY");
        //@ check k == j;
        //@ check j.length() == 5;
        String t = j.toString();
        //@ check t.equals("EMPTY");
    }

    public static void adding() {
        StringJoiner j = new StringJoiner("-");
        StringJoiner k = j.add("a");
        //@ check k == j;
        j.add("b");
        StringJoiner other = new StringJoiner("+");
        StringJoiner m = j.merge(other);
        //@ check m == j;
        //@ check j.length() >= 0;
    }

    public static void nulls() {
        try {
            new StringJoiner(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
        try {
            new StringJoiner(",", null, "]");
            //@ unreachable;
        } catch (NullPointerException e) {
        }
        StringJoiner j = new StringJoiner(",");
        try {
            j.setEmptyValue(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
        try {
            j.merge(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void wrong_empty_1() {
        StringJoiner j = new StringJoiner(",", "[", "]");
        //@ check j.length() != 2;
    }

    public static void wrong_empty_2() {
        StringJoiner j = new StringJoiner(",", "[", "]");
        String s = j.toString();
        //@ check !(s.equals("[]"));
    }

    public static void wrong_empty_3() {
        StringJoiner j = new StringJoiner(",", "[", "]");
        String s = j.toString();
        StringJoiner k = j.setEmptyValue("EMPTY");
        //@ check k != j;
    }

    public static void wrong_empty_4() {
        StringJoiner j = new StringJoiner(",", "[", "]");
        String s = j.toString();
        StringJoiner k = j.setEmptyValue("EMPTY");
        //@ check j.length() != 5;
    }

    public static void wrong_empty_5() {
        StringJoiner j = new StringJoiner(",", "[", "]");
        String s = j.toString();
        StringJoiner k = j.setEmptyValue("EMPTY");
        String t = j.toString();
        //@ check !(t.equals("EMPTY"));
    }

    public static void wrong_adding_1() {
        StringJoiner j = new StringJoiner("-");
        StringJoiner k = j.add("a");
        //@ check k != j;
    }

    public static void wrong_adding_2() {
        StringJoiner j = new StringJoiner("-");
        StringJoiner k = j.add("a");
        j.add("b");
        StringJoiner other = new StringJoiner("+");
        StringJoiner m = j.merge(other);
        //@ check m != j;
    }

    public static void wrong_adding_3() {
        StringJoiner j = new StringJoiner("-");
        StringJoiner k = j.add("a");
        j.add("b");
        StringJoiner other = new StringJoiner("+");
        StringJoiner m = j.merge(other);
        //@ check !(j.length() >= 0);
    }
}
