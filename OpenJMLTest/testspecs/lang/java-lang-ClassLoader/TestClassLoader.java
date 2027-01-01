import java.lang.*;
import java.util.*;
import java.net.URL;
import java.io.*;

public class TestClassLoader {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create(sample());
        query(sample());
        load(sample());
        resources(sample());
        system();
        assertions(sample());
        nullResource(sample(), null);
        nullPackage(sample(), null);
        System.out.println("DONE");
    }

    static class Loader extends ClassLoader {
        //@ public normal_behavior
        //@   ensures getParent() == p;
        //@ pure
        public Loader(/*@ nullable */ ClassLoader p) { super(p); }
    }
    static ClassLoader sample() {
        return new Loader(null);
    }

    public static void create(ClassLoader p) {
        ClassLoader c = new Loader(p);
        /*@ nullable */ ClassLoader q = c.getParent();
        //@ check q == p;
    }

    public static void query(ClassLoader c) {
        /*@ nullable */ String a = c.getName();
        /*@ nullable */ String b = c.getName();
        boolean n = c.getUnnamedModule().isNamed();
        boolean r = c.isRegisteredAsParallelCapable();
        Package[] k = c.getDefinedPackages();
        /*@ nullable */ Package p = c.getDefinedPackage("x");
        //@ check a == b && !n && k != null;
    }

    public static void load(ClassLoader c) {
        try {
            Class<?> k = c.loadClass("java.lang.String");
            //@ check k != null;
        } catch (ClassNotFoundException | RuntimeException e) {
        }
    }

    public static void resources(ClassLoader c) {
        try {
            /*@ nullable */ URL u = c.getResource("no/such");
            /*@ nullable */ InputStream s = c.getResourceAsStream("no/such");
            Enumeration<URL> e = c.getResources("no/such");
            Object r = c.resources("no/such");
            //@ check e != null && r != null;
        } catch (IOException | RuntimeException e) {
        }
    }

    public static void system() {
        try {
            ClassLoader s = ClassLoader.getSystemClassLoader();
            ClassLoader p = ClassLoader.getPlatformClassLoader();
            /*@ nullable */ URL u = ClassLoader.getSystemResource("no/such");
            /*@ nullable */ InputStream i = ClassLoader.getSystemResourceAsStream("no/such");
            Enumeration<URL> e = ClassLoader.getSystemResources("no/such");
            //@ check s != null && p != null && e != null;
        } catch (IOException | RuntimeException e) {
        }
    }

    public static void assertions(ClassLoader c) {
        c.setDefaultAssertionStatus(true);
        c.setPackageAssertionStatus("a", true);
        c.setClassAssertionStatus("a.B", false);
        c.clearAssertionStatus();
        /*@ nullable */ String a = c.getName();
        /*@ nullable */ String b = c.getName();
        //@ check a == b;
    }

    public static void nullResource(ClassLoader c, /*@ nullable */ String s) {
        //@ assume s == null;
        try {
            c.getResource(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullPackage(ClassLoader c, /*@ nullable */ String s) {
        //@ assume s == null;
        try {
            c.getDefinedPackage(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
