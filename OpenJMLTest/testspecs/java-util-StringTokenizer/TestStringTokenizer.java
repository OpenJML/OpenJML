import java.util.NoSuchElementException;
import java.util.StringTokenizer;

public class TestStringTokenizer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        tokens();
        returnDelims();
        emptyString();
        nullString();
        System.out.println("DONE");
    }

    public static void tokens() {
        StringTokenizer t = new StringTokenizer("ab,c", ",");
        boolean b = t.hasMoreTokens();
        //@ assert b;
        String s = t.nextToken();
        //@ assert s.length() > 0;
        int n = t.countTokens();
        //@ assert n >= 0;
    }

    public static void returnDelims() {
        StringTokenizer t = new StringTokenizer(",", ",", true);
        boolean b = t.hasMoreTokens();
        //@ assert b;
        String s = t.nextToken();
        //@ assert s.length() == 1;
        boolean c = t.hasMoreTokens();
        //@ assert !c;
    }

    public static void emptyString() {
        StringTokenizer t = new StringTokenizer("");
        boolean b = t.hasMoreTokens();
        //@ assert !b;
        int n = t.countTokens();
        //@ assert n == 0;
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
}
