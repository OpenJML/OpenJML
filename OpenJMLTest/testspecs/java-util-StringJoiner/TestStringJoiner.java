import java.util.StringJoiner;

public class TestStringJoiner {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        adding();
        nulls();
        System.out.println("DONE");
    }

    public static void empty() {
        StringJoiner j = new StringJoiner(",", "[", "]");
        //@ assert j.length() == 2;
        String s = j.toString();
        //@ assert s.equals("[]");
        StringJoiner k = j.setEmptyValue("EMPTY");
        //@ assert k == j;
        //@ assert j.length() == 5;
        String t = j.toString();
        //@ assert t.equals("EMPTY");
    }

    public static void adding() {
        StringJoiner j = new StringJoiner("-");
        StringJoiner k = j.add("a");
        //@ assert k == j;
        j.add("b");
        StringJoiner other = new StringJoiner("+");
        StringJoiner m = j.merge(other);
        //@ assert m == j;
        //@ assert j.length() >= 0;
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
}
