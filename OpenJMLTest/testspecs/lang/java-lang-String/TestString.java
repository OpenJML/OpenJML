import java.util.regex.PatternSyntaxException;

/** Tests of String.concat, split, valueOf(char[],int,int) and getBytes(int,int,byte[],int) (#1357); other methods are not yet covered.
    Each wrong_ method has one claim that is false in Java. */
@SuppressWarnings("deprecation")
public class TestString {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        concat("abc", "de");
        concatNull("abc");
        wrong_concatNull("abc");
        wrong_concatLength("abc", "de");
        split("a,b", ",");
        split("", ",");
        split("a,b", "(");
        splitLimit("a,b,c", ",");
        splitLimit("a,b,c", "(");
        wrong_splitThrows("abc");
        wrong_splitNotEmpty(",");
        wrong_splitLimitThrows("abc");
        wrong_splitLimitLength("abc");
        valueOf(new char[]{'a','b','c'});
        valueOfThrows(new char[]{'a','b','c'});
        wrong_valueOfThrows(new char[]{'a','b','c'});
        getBytes();
        getBytesThrows();
        wrong_getBytesShort();
        wrong_getBytesNegative();
        System.out.println("END");
    }

    public static void concat(String s, String t) {
        String r = s.concat(t);
        //@ check r.length() == s.length() + t.length();
    }

    public static void concatNull(String s) {
        boolean threw = false;
        try { s.concat(null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void wrong_concatNull(String s) {
        boolean threw = false;
        try { s.concat(null); } catch (NullPointerException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_concatLength(String s, String t) {
        String r = s.concat(t);
        //@ check r.length() == s.length();
    }

    public static void split(String s, String regex) {
        try {
            String[] r = s.split(regex);
            //@ check s.length() == 0 ==> r.length == 1;
            //@ check r.length > 0 ==> r[0] != null;
        } catch (PatternSyntaxException e) {
        }
    }

    public static void splitLimit(String s, String regex) {
        try {
            String[] r = s.split(regex, 2);
            //@ check 1 <= r.length <= 2;
            //@ check r[0] != null;
            r = s.split(regex, -1);
            //@ check 1 <= r.length;
        } catch (PatternSyntaxException e) {
        }
    }

    public static void wrong_splitThrows(String s) {
        boolean threw = false;
        try { s.split("("); } catch (PatternSyntaxException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_splitNotEmpty(String s) {
        try {
            String[] r = s.split(",");
            //@ check r.length >= 1;
        } catch (PatternSyntaxException e) {
        }
    }

    public static void wrong_splitLimitThrows(String s) {
        boolean threw = false;
        try { s.split("(", 2); } catch (PatternSyntaxException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_splitLimitLength(String s) {
        try {
            String[] r = s.split("b", 5);
            //@ check r.length == 5;
        } catch (PatternSyntaxException e) {
        }
    }

    //@ requires data.length == 3;
    public static void valueOf(char[] data) {
        String s = String.valueOf(data, 0, 3);
        //@ check s.length() == 3;
        //@ check s.charAt(2) == data[2];
        s = String.valueOf(data, 3, 0);
        //@ check s.length() == 0;
    }

    //@ requires data.length == 3;
    public static void valueOfThrows(char[] data) {
        boolean threw = false;
        try { String.valueOf(data, 1, 3); } catch (StringIndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    //@ requires data.length == 3;
    public static void wrong_valueOfThrows(char[] data) {
        boolean threw = false;
        try { String.valueOf(data, 1, 3); } catch (StringIndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void getBytes() {
        byte[] b = new byte[3];
        "abc".getBytes(0, 3, b, 0);
        //@ check b[1] == 'b';
    }

    public static void getBytesThrows() {
        boolean threw = false;
        try { "abc".getBytes(1, 4, new byte[3], 0); } catch (StringIndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void wrong_getBytesShort() {
        boolean threw = false;
        try { "abc".getBytes(0, 3, new byte[2], 0); } catch (StringIndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_getBytesNegative() {
        boolean threw = false;
        try { "abc".getBytes(0, 3, new byte[3], -1); } catch (StringIndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }
}
