// #1357: specs of String.concat, split, valueOf(char[],int,int) and getBytes(int,int,byte[],int) that contradicted Java's behavior.
// Every wrong_ method makes a claim that is false in Java, which must be reported. The other methods must verify.
import java.util.regex.PatternSyntaxException;

@SuppressWarnings("deprecation")
public class TestJava {
    public static void wrong_concatNull() {
        boolean threw = false;
        try { "abc".concat(null); } catch (NullPointerException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_splitBadRegex() {
        boolean threw = false;
        try { "abc".split("("); } catch (PatternSyntaxException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_splitLimitBadRegex() {
        boolean threw = false;
        try { "abc".split("(", 2); } catch (PatternSyntaxException e) { threw = true; }
        //@ check !threw;
    }

    // ",".split(",") is an empty array
    public static void wrong_splitFirst(String s) {
        String r = s.split(",")[0];
    }

    public static void valueOfWholeArray() {
        String.valueOf(new char[3], 0, 3);
    }

    public static void getBytesExactFit() {
        "abc".getBytes(0, 3, new byte[3], 0);
    }
}
