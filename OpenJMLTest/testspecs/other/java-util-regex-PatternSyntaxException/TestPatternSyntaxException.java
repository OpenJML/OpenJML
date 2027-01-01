import java.util.regex.*;

public class TestPatternSyntaxException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct("d", "p(", 1);
        construct_null();
        message();
        initCause();
        System.out.println("DONE");
    }

    public static void construct(/*@ nullable */ String d, /*@ nullable */ String p, int i) {
        PatternSyntaxException e = new PatternSyntaxException(d, p, i);
        //@ check e.getDescription() == d && e.getPattern() == p && e.getIndex() == i;
        //@ check e.getCause() == null;
    }

    public static void construct_null() {
        PatternSyntaxException e = new PatternSyntaxException(null, null, -1);
        /*@ nullable */ String d = e.getDescription();
        /*@ nullable */ String p = e.getPattern();
        int i = e.getIndex();
        //@ check d == null && p == null && i == -1;
    }

    public static void message() {
        PatternSyntaxException e = new PatternSyntaxException("d", "p(", 1);
        /*@ nullable */ String m = e.getMessage();
        //@ check m != null;
    }

    public static void initCause() {
        PatternSyntaxException e = new PatternSyntaxException("d", "p(", 1);
        Throwable c = new RuntimeException();
        e.initCause(c);
        //@ check e.getCause() == c;
    }
}
