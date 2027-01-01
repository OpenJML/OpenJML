import java.lang.*;
import java.util.*;
import java.lang.reflect.*;
import java.io.*;

public class TestClassNames {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        names(String.class);
        byName();
        inModule(String.class.getModule());
        nullName(null);
        nullModule(null);
        create(Object.class);
        resources(String.class);
        nullResource(String.class, null);
        nullStream(String.class, null);
        System.out.println("DONE");
    }

    public static void names(Class<?> c) {
        String a = c.toGenericString();
        String b = c.getPackageName();
        String d = c.getPackageName();
        String e = c.getTypeName();
        /*@ nullable */ String f = c.getCanonicalName();
        String g = c.descriptorString();
        Object o = c.describeConstable();
        Object m = c.getModule();
        //@ check b == d && a != null && e != null && g != null && o != null && m != null;
    }

    public static void byName() {
        try {
            Class<?> a = Class.forName("java.lang.String", true, null);
            //@ check a != null;
        } catch (ClassNotFoundException e) {
        }
    }

    public static void inModule(Module m) {
        /*@ nullable */ Class<?> a = Class.forName(m, "no.Such");
        boolean b = a == null || a != null;
        //@ check b;
    }

    public static void nullName(/*@ nullable */ String z) {
        //@ assume z == null;
        try {
            Class.forName(z, false, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (ClassNotFoundException e) {
        }
    }

    public static void nullModule(/*@ nullable */ Module z) {
        //@ assume z == null;
        try {
            Class.forName(z, "a");
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void create(Class<Object> c) {
        try {
            Object a = c.newInstance();
            Object b = c.newInstance();
            //@ check a != b;
        } catch (Exception e) {
        }
    }

    public static void resources(Class<?> c) {
        /*@ nullable */ Object u = c.getResource("no/such");
        /*@ nullable */ InputStream s = c.getResourceAsStream("no/such");
        Object d = c.getProtectionDomain();
        /*@ nullable */ Object g = c.getSigners();
        boolean b = c.desiredAssertionStatus();
        //@ check d != null;
    }

    public static void nullResource(Class<?> c, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            c.getResource(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullStream(Class<?> c, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            c.getResourceAsStream(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
