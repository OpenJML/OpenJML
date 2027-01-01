import java.lang.*;
import java.util.*;
import java.io.*;
import java.lang.annotation.Annotation;

public class TestModule {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(String.class.getModule());
        packages(String.class.getModule());
        add(TestModule.class.getModule());
        nullRead(String.class.getModule(), null);
        nullPackage(String.class.getModule(), null);
        nullExport(String.class.getModule(), null);
        resource(String.class.getModule());
        System.out.println("DONE");
    }

    public static void query(Module m) {
        /*@ nullable */ String a = m.getName();
        /*@ nullable */ String b = m.getName();
        boolean n = m.isNamed();
        /*@ nullable */ ClassLoader c = m.getClassLoader();
        /*@ nullable */ Object d = m.getDescriptor();
        /*@ nullable */ Object l = m.getLayer();
        Set<String> p = m.getPackages();
        boolean r = m.canRead(m);
        String s = m.toString();
        //@ check a == b && r && n == (a != null) && n == (d != null);
    }

    public static void packages(Module m) {
        boolean a = m.isExported("java.lang");
        boolean b = m.isExported("java.lang", m);
        boolean c = m.isOpen("java.lang");
        boolean d = m.isOpen("java.lang", m);
        boolean e = m.canUse(String.class);
        Annotation[] x = m.getAnnotations();
        Annotation[] y = m.getDeclaredAnnotations();
        //@ check x.length > 0 ==> x != y;
    }

    public static void add(Module m) {
        try {
            Module a = m.addReads(m);
            Module b = m.addUses(String.class);
            Module c = m.addExports("p", m);
            Module d = m.addOpens("p", m);
            //@ check a == m && b == m && c == m && d == m;
        } catch (IllegalCallerException | IllegalArgumentException e) {
        }
    }

    public static void nullRead(Module m, /*@ nullable */ Module z) {
        //@ assume z == null;
        try {
            m.canRead(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullPackage(Module m, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            m.isExported(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullExport(Module m, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            m.addExports(z, m);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        } catch (IllegalCallerException e) {
        }
    }

    public static void resource(Module m) {
        try {
            /*@ nullable */ InputStream s = m.getResourceAsStream("no/such");
            boolean b = s == null || s != null;
            //@ check b;
        } catch (IOException | RuntimeException e) {
        }
    }
}
