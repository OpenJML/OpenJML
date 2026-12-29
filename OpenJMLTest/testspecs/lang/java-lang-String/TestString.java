import java.io.UnsupportedEncodingException;
import java.nio.charset.StandardCharsets;
import java.util.Locale;
import java.util.regex.PatternSyntaxException;

/** Tests of the String methods whose specs were corrected for #1357; other methods are not yet covered.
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
        getChars();
        getCharsThrows();
        wrong_getCharsShort();
        wrong_getCharsNegative();
        caseConversion();
        wrong_upperLength("\u00df");
        wrong_lowerLength("\u0130");
        trim(" a ");
        trim("  ");
        wrong_trimNotEmpty("  ");
        startsWith("abc");
        wrong_startsWithNegative("abc");
        equalsIgnoreCaseNull("abc");
        wrong_equalsIgnoreCaseNull("abc");
        getBytesEncoding("abc");
        wrong_getBytesEncoding("abc");
        newCharset(new byte[]{'a','b','c'});
        newCharsetThrows(new byte[]{'a','b','c'});
        wrong_newCharsetThrows(new byte[]{'a','b','c'});
        newCharsetAll(new byte[]{'a','b','c'});
        try { wrong_newCharsetNull(null); } catch (NullPointerException e) { System.out.println("NullPointerException"); }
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
        byte[] b = new byte[4];
        "abc".getBytes(1, 3, b, 2);
        //@ check b[2] == 'b' && b[3] == 'c';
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

    public static void getChars() {
        char[] c = new char[4];
        "abc".getChars(1, 3, c, 2);
        //@ check c[2] == 'b' && c[3] == 'c';
    }

    public static void getCharsThrows() {
        boolean threw = false;
        try { "abc".getChars(1, 4, new char[3], 0); } catch (StringIndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void wrong_getCharsShort() {
        boolean threw = false;
        try { "abc".getChars(0, 3, new char[2], 0); } catch (StringIndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_getCharsNegative() {
        boolean threw = false;
        try { "abc".getChars(0, 3, new char[3], -1); } catch (StringIndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void caseConversion() {
        String u = "abc".toUpperCase(Locale.ROOT);
        //@ check u != null;
        String l = "ABC".toLowerCase(Locale.ROOT);
        //@ check l != null;
    }

    public static void wrong_upperLength(String s) {
        String u = s.toUpperCase(Locale.ROOT);
        //@ check u.length() == s.length();
    }

    public static void wrong_lowerLength(String s) {
        String l = s.toLowerCase(Locale.ROOT);
        //@ check l.length() == s.length();
    }

    public static void trim(String s) {
        String t = s.trim();
        //@ check t.length() <= s.length();
        //@ check t.length() > 0 ==> t.charAt(0) > ' ';
    }

    public static void wrong_trimNotEmpty(String s) {
        String t = s.trim();
        //@ check t.length() > 0;
    }

    public static void startsWith(String s) {
        boolean b = s.startsWith("", -1);
        //@ check !b;
    }

    public static void wrong_startsWithNegative(String s) {
        boolean b = s.startsWith("", -1);
        //@ check b;
    }

    public static void equalsIgnoreCaseNull(String s) {
        boolean b = s.equalsIgnoreCase(null);
        //@ check !b;
    }

    public static void wrong_equalsIgnoreCaseNull(String s) {
        boolean b = s.equalsIgnoreCase(null);
        //@ check b;
    }

    public static void getBytesEncoding(String s) {
        try {
            byte[] b = s.getBytes("UTF-8");
            //@ check b != null;
        } catch (UnsupportedEncodingException e) {
        }
    }

    public static void wrong_getBytesEncoding(String s) {
        boolean threw = false;
        try { s.getBytes("no-such-charset"); } catch (UnsupportedEncodingException e) { threw = true; }
        //@ check !threw;
    }

    //@ requires data.length == 3;
    public static void newCharset(byte[] data) {
        String s = new String(data, 1, 2, StandardCharsets.US_ASCII);
        //@ check s.length() <= 2;
    }

    //@ requires data.length == 3;
    public static void newCharsetThrows(byte[] data) {
        boolean threw = false;
        try { new String(data, 1, 3, StandardCharsets.US_ASCII); } catch (StringIndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    //@ requires data.length == 3;
    public static void wrong_newCharsetThrows(byte[] data) {
        boolean threw = false;
        try { new String(data, 1, 3, StandardCharsets.US_ASCII); } catch (StringIndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void newCharsetAll(byte[] data) {
        String s = new String(data, StandardCharsets.US_ASCII);
        //@ check s.length() <= data.length;
    }

    // A caller is to be warned about the null argument
    public static void wrong_newCharsetNull(byte /*@ nullable */ [] data) {
        new String(data, StandardCharsets.US_ASCII);
    }
}
