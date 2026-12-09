import java.util.NoSuchElementException;
import java.util.StringTokenizer;

public class TestStringTokenizer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        tokens();
        wrong_tokens();
        returnDelims();
        wrong_returnDelims();
        emptyString();
        wrong_emptyString();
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

    public static void wrong_tokens() {
        StringTokenizer t = new StringTokenizer("ab,c", ",");
        // Hint: the solver does not find the witness for _hasMore(0) unaided
        //-RAC@ check !(t._str.charAt(0) == 'a' && !t._isDelim('a'));
        boolean b = t.hasMoreTokens();
        //@ check !b;
        String s = t.nextToken();
        //@ check !(s.length() > 0);
        int n = t.countTokens();
        //@ check !(n >= 0);
    }

    public static void wrong_returnDelims() {
        StringTokenizer t = new StringTokenizer(",", ",", true);
        boolean b = t.hasMoreTokens();
        //@ check !b;
        String s = t.nextToken();
        //@ check s.length() != 1;
        boolean c = t.hasMoreTokens();
        //@ check c;
    }

    public static void wrong_emptyString() {
        StringTokenizer t = new StringTokenizer("");
        boolean b = t.hasMoreTokens();
        //@ check b;
        int n = t.countTokens();
        //@ check n != 0;
        try {
            t.nextToken();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }
}
