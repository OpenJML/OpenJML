import java.util.NoSuchElementException;
import java.util.StringTokenizer;

public class TestStringTokenizer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        tokens();
        wrong_tokens_1();
        wrong_tokens_2();
        wrong_tokens_3();
        wrong_tokens_4();
        returnDelims();
        wrong_returnDelims_1();
        wrong_returnDelims_2();
        wrong_returnDelims_3();
        emptyString();
        wrong_emptyString_1();
        wrong_emptyString_2();
        nullString();
        System.out.println("DONE");
    }

    public static void tokens() {
        StringTokenizer t = new StringTokenizer("ab,c", ",");
        // Hint: the solver does not find the witness for _hasMore(0) unaided
        //-RAC@ check t._str.charAt(0) == 'a' && !t._isDelim('a');
        boolean b = t.hasMoreTokens();
        //@ check b;
        String s = t.nextToken();
        //@ check s.length() > 0;
        int n = t.countTokens();
        //@ check n >= 0;
    }

    public static void returnDelims() {
        StringTokenizer t = new StringTokenizer(",", ",", true);
        boolean b = t.hasMoreTokens();
        //@ check b;
        String s = t.nextToken();
        //@ check s.length() == 1;
        boolean c = t.hasMoreTokens();
        //@ check !c;
    }

    public static void emptyString() {
        StringTokenizer t = new StringTokenizer("");
        boolean b = t.hasMoreTokens();
        //@ check !b;
        int n = t.countTokens();
        //@ check n == 0;
        try {
            t.nextToken();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void nullString() {
        try {
            new StringTokenizer(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void wrong_tokens_1() {
        StringTokenizer t = new StringTokenizer("ab,c", ",");
        // Hint: the solver does not find the witness for _hasMore(0) unaided
        //-RAC@ check !(t._str.charAt(0) == 'a' && !t._isDelim('a'));
    }

    public static void wrong_tokens_2() {
        StringTokenizer t = new StringTokenizer("ab,c", ",");
        boolean b = t.hasMoreTokens();
        //@ check !b;
    }

    public static void wrong_tokens_3() {
        StringTokenizer t = new StringTokenizer("ab,c", ",");
        boolean b = t.hasMoreTokens();
        String s = t.nextToken();
        //@ check !(s.length() > 0);
    }

    public static void wrong_tokens_4() {
        StringTokenizer t = new StringTokenizer("ab,c", ",");
        boolean b = t.hasMoreTokens();
        String s = t.nextToken();
        int n = t.countTokens();
        //@ check !(n >= 0);
    }

    public static void wrong_returnDelims_1() {
        StringTokenizer t = new StringTokenizer(",", ",", true);
        boolean b = t.hasMoreTokens();
        //@ check !b;
    }

    public static void wrong_returnDelims_2() {
        StringTokenizer t = new StringTokenizer(",", ",", true);
        boolean b = t.hasMoreTokens();
        String s = t.nextToken();
        //@ check s.length() != 1;
    }

    public static void wrong_returnDelims_3() {
        StringTokenizer t = new StringTokenizer(",", ",", true);
        boolean b = t.hasMoreTokens();
        String s = t.nextToken();
        boolean c = t.hasMoreTokens();
        //@ check c;
    }

    public static void wrong_emptyString_1() {
        StringTokenizer t = new StringTokenizer("");
        boolean b = t.hasMoreTokens();
        //@ check b;
    }

    public static void wrong_emptyString_2() {
        StringTokenizer t = new StringTokenizer("");
        boolean b = t.hasMoreTokens();
        int n = t.countTokens();
        //@ check n != 0;
    }
}
