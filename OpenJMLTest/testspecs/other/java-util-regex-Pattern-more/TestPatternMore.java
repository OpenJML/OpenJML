import java.util.regex.*;
import java.util.*;

public class TestPatternMore {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        compile();
        compileNull();
        badFlags(512);
        matcherNull(Pattern.compile("a+(b)?"));
        splitNull(Pattern.compile("a+(b)?"));
        quoteNull();
        split(Pattern.compile("a+(b)?"), "xay");
        other(Pattern.compile("a+(b)?"));
        matches();
        System.out.println("DONE");
    }

    public static void compile() {
        try {
            Pattern p = Pattern.compile("a+");
            String s = p.pattern();
            //@ check s == "a+";
            Pattern q = Pattern.compile("b", Pattern.LITERAL | Pattern.CASE_INSENSITIVE);
        } catch (IllegalArgumentException e) {
        }
    }

    public static void compileNull() {
        try {
            Pattern.compile(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void badFlags(int f) {
        //@ assume f > 511;
        try {
            Pattern.compile("a", f);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void matcherNull(Pattern p) {
        try {
            p.matcher(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void splitNull(Pattern p) {
        try {
            p.split(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void quoteNull() {
        try {
            Pattern.quote(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void split(Pattern p, String x) {
        String[] a = p.split(x);
        String[] b = p.split(x, 1);
        String[] c = p.splitWithDelimiters(x, 2);
        Object d = p.splitAsStream(x);
        //@ check a != b && b.length <= 1 && c.length <= 3;
    }

    public static void other(Pattern p) {
        String s = p.toString();
        String r = p.pattern();
        String q = Pattern.quote("a");
        int f = p.flags();
        Object m = p.namedGroups();
        Object a = p.asPredicate();
        Object b = p.asMatchPredicate();
        //@ check s == r && q.length() >= 5 && m != null && a != null && b != null;
    }

    public static void matches() {
        try {
            boolean b = Pattern.matches("a", "a");
        } catch (PatternSyntaxException e) {
        }
    }
}
