import java.lang.*;
import java.util.*;
import java.util.function.*;
import java.util.stream.*;

public class TestStringLines {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        index("abc", 0, 2);
        indexString("abc");
        indexOut("abc");
        indexStringOut("abc");
        split("abc");
        join();
        joinList(List.of("a", "b"));
        joinNull(null);
        strip(" a ");
        stripEnds(" a ");
        blank();
        notBlank("abc");
        lines();
        stripIndent("  a");
        escapes("a\\n");
        transform("abc");
        transformNull("abc", null);
        format();
        repeat("abc", 3);
        repeatNegative("abc");
        System.out.println("DONE");
    }

    public static void index(String s, int i, int j) {
        //@ assume 0 <= i <= j <= s.length();
        int k = s.indexOf('b', i, j);
        //@ check k == -1 || s.charAt(k) == 'b';
        //@ check k < j || k == -1;
    }

    public static void indexString(String s) {
        int k = s.indexOf("b", 0, s.length());
        //@ check k == -1 || k + 1 <= s.length();
    }

    public static void indexOut(String s) {
        //@ assume s.length() < 100;
        try {
            s.indexOf('b', 0, s.length() + 1);
            //@ unreachable;
        } catch (StringIndexOutOfBoundsException e) {
        }
    }

    public static void indexStringOut(String s) {
        try {
            s.indexOf("b", -1, 0);
            //@ unreachable;
        } catch (StringIndexOutOfBoundsException e) {
        }
    }

    public static void split(String s) {
        try {
            String[] a = s.splitWithDelimiters("b", 5);
            String[] b = s.splitWithDelimiters("b", -1);
            //@ check a.length >= 1 && b != a;
        } catch (java.util.regex.PatternSyntaxException e) {
        }
    }

    public static void join() {
        String a = String.join(",");
        String b = String.join(",", "x", "y");
        int n = a.length();
        //@ check n == 0;
    }

    public static void joinList(List<String> l) {
        try {
            String a = String.join(",", l);
            boolean b = a.length() >= 0;
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void joinNull(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            String.join(s, "a");
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void strip(String s) {
        String a = s.strip();
        boolean b = s.isBlank();
        int n = a.length();
        //@ check (n == 0) == b && n <= s.length();
        //@ check n > 0 ==> !Character.isWhitespace(a.charAt(0));
    }

    public static void stripEnds(String s) {
        String a = s.stripLeading();
        String b = s.stripTrailing();
        boolean x = s.endsWith(a);
        boolean y = s.startsWith(b);
        //@ check x && y;
    }

    public static void blank() {
        boolean a = "".isBlank();
        //@ check a;
    }

    public static void notBlank(String s) {
        //@ assume s.length() > 0 && !Character.isWhitespace(s.charAt(0));
        boolean a = s.isBlank();
        //@ check !a;
    }

    public static void lines() {
        long n = "".lines().count();
        String i = "".indent(3);
        int k = i.length();
        //@ check n == 0 && k == 0;
    }

    public static void stripIndent(String s) {
        String a = s.stripIndent();
        int n = a.length();
        //@ check n <= s.length();
    }

    public static void escapes(String s) {
        try {
            String a = s.translateEscapes();
            int n = a.length();
            //@ check n <= s.length();
        } catch (IllegalArgumentException e) {
        }
    }

    public static void transform(String s) {
        try {
            /*@ nullable */ Integer n = s.transform(x -> 5);
            boolean b = n == null || n != null;
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void transformNull(String s, /*@ nullable */ Function<String, String> f) {
        //@ assume f == null;
        try {
            s.transform(f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void format() {
        try {
            String a = String.format(Locale.US, "%d", 5);
            String b = "%s".formatted("x");
            boolean c = a.length() >= 0 && b.length() >= 0;
            //@ check c;
        } catch (IllegalFormatException e) {
        }
    }

    public static void repeat(String s, int n) {
        //@ assume 0 <= n < 100 && s.length() < 100;
        String r = s.repeat(n);
        String q = s.repeat(1);
        int k = r.length();
        //@ check k == n * s.length() && q == s;
    }

    public static void repeatNegative(String s) {
        try {
            s.repeat(-1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }
}
