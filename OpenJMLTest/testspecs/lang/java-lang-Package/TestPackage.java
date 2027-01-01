import java.lang.*;
import java.util.*;
import java.lang.annotation.Annotation;

public class TestPackage {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        names(String.class.getPackage());
        annotations(String.class.getPackage());
        all();
        nullUrl(String.class.getPackage(), null);
        nullPackage(null);
        compatible(String.class.getPackage());
        System.out.println("DONE");
    }

    public static void names(Package p) {
        String a = p.getName();
        String b = p.getName();
        /*@ nullable */ String c = p.getSpecificationTitle();
        /*@ nullable */ String d = p.getSpecificationVersion();
        /*@ nullable */ String e = p.getSpecificationVendor();
        /*@ nullable */ String f = p.getImplementationTitle();
        /*@ nullable */ String g = p.getImplementationVersion();
        /*@ nullable */ String h = p.getImplementationVendor();
        boolean s = p.isSealed();
        String t = p.toString();
        int k = p.hashCode();
        //@ check a == b;
    }

    public static void annotations(Package p) {
        /*@ nullable */ Deprecated d = p.getAnnotation(Deprecated.class);
        boolean b = p.isAnnotationPresent(Deprecated.class);
        Annotation[] x = p.getAnnotations();
        Annotation[] y = p.getDeclaredAnnotations();
        /*@ nullable */ Deprecated e = p.getDeclaredAnnotation(Deprecated.class);
        Deprecated[] f = p.getAnnotationsByType(Deprecated.class);
        Deprecated[] g = p.getDeclaredAnnotationsByType(Deprecated.class);
        //@ check x.length > 0 ==> x != y;
        //@ check f.length > 0 ==> f != g;
    }

    public static void all() {
        Package[] a = Package.getPackages();
        /*@ nullable */ Package q = Package.getPackage("java.lang");
        //@ check a.length == 0 || a[0] != null;
    }

    public static void nullUrl(Package p, /*@ nullable */ java.net.URL u) {
        //@ assume u == null;
        try {
            p.isSealed(u);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullPackage(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            Package.getPackage(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void compatible(Package p) {
        try {
            boolean b = p.isCompatibleWith("1.2");
            boolean c = b || !b;
            //@ check c;
        } catch (NumberFormatException e) {
        }
    }
}
