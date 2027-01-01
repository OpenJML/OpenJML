import java.lang.*;
import java.util.*;
import java.io.*;

public class TestSystemMore {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        various();
        property();
        clearNull(null);
        clearEmpty();
        channel();
        manager();
        loadNull(null);
        loadLibraryNull(null);
        System.out.println("DONE");
    }

    public static void various() {
        /*@ nullable */ Console c = System.console();
        Map<String, String> m = System.getenv();
        /*@ nullable */ SecurityManager s = System.getSecurityManager();
        System.runFinalization();
        //@ check m != null;
    }

    public static void property() {
        System.clearProperty("no.such.property");
        boolean b = true;
        //@ check b;
    }

    public static void clearNull(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            System.clearProperty(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void clearEmpty() {
        try {
            System.clearProperty("");
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void channel() {
        try {
            /*@ nullable */ Object c = System.inheritedChannel();
            boolean b = c == null || c != null;
            //@ check b;
        } catch (IOException e) {
        }
    }

    public static void manager() {
        try {
            System.setSecurityManager(null);
            boolean b = true;
            //@ check b;
        } catch (UnsupportedOperationException | SecurityException e) {
        }
    }

    public static void loadNull(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            System.load(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void loadLibraryNull(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            System.loadLibrary(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
