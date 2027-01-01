import java.lang.*;
import java.util.*;
import java.util.function.*;

public class TestSystemLogger {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        log(System.getLogger("x"));
        level(System.Logger.Level.INFO);
        finder();
        nullLevel(System.getLogger("x"), null);
        nullSupplier(System.getLogger("x"), null);
        nullObject(System.getLogger("x"), null);
        nullName(null);
        System.out.println("DONE");
    }

    public static void log(System.Logger g) {
        try {
            boolean b = g.isLoggable(System.Logger.Level.DEBUG);
            String n = g.getName();
            //@ check n != null;
            g.log(System.Logger.Level.DEBUG, "a");
            g.log(System.Logger.Level.DEBUG, () -> "a");
            g.log(System.Logger.Level.DEBUG, new Object());
            g.log(System.Logger.Level.DEBUG, "a", new RuntimeException());
            g.log(System.Logger.Level.DEBUG, () -> "a", new RuntimeException());
            g.log(System.Logger.Level.DEBUG, "a", "b");
            g.log(System.Logger.Level.DEBUG, (ResourceBundle)null, "a", new RuntimeException());
            g.log(System.Logger.Level.DEBUG, (ResourceBundle)null, "a", "b");
        } catch (RuntimeException e) {
        }
    }

    public static void level(System.Logger.Level v) {
        String n = v.getName();
        int s = v.getSeverity();
        int r = v.getSeverity();
        //@ check n != null && s == r;
    }

    public static void finder() {
        try {
            System.LoggerFinder f = System.LoggerFinder.getLoggerFinder();
            System.Logger g = f.getLogger("x", String.class.getModule());
            System.Logger h = f.getLocalizedLogger("x", null, String.class.getModule());
            //@ check g != null && h != null;
        } catch (RuntimeException e) {
        }
    }

    public static void nullLevel(System.Logger g, /*@ nullable */ System.Logger.Level v) {
        //@ assume v == null;
        try {
            g.isLoggable(v);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullSupplier(System.Logger g, /*@ nullable */ Supplier<String> v) {
        //@ assume v == null;
        try {
            g.log(System.Logger.Level.DEBUG, v);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullObject(System.Logger g, /*@ nullable */ Object v) {
        //@ assume v == null;
        try {
            g.log(System.Logger.Level.DEBUG, v);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullName(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            System.getLogger(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalCallerException e) {
        }
    }
}
