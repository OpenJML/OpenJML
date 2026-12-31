import java.lang.*;
import java.util.*;
import java.lang.reflect.*;

public class TestClassKinds {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        kinds(String.class);
        superclass(String.class);
        arrays(String.class);
        arrayType(String.class);
        voidArray();
        primitive();
        constants(String.class);
        nest(String.class);
        nullNestmate(String.class, null);
        subclass(Integer.class);
        notSubclass(String.class);
        nullSubclass(String.class, null);
        System.out.println("DONE");
    }

    public static void kinds(Class<?> c) {
        boolean a = c.isAnnotation();
        boolean i = c.isInterface();
        boolean s = c.isSynthetic();
        boolean n = c.isAnonymousClass();
        boolean l = c.isLocalClass();
        boolean m = c.isMemberClass();
        boolean h = c.isHidden();
        boolean d = c.isSealed();
        boolean r = c.isArray();
        int k = c.getModifiers();
        //@ check a ==> i;
        //@ check !(n && l) && !(n && m) && !(l && m) && 0 <= k <= 65535;
        //@ check d ==> !r;
    }

    public static void superclass(Class<?> c) {
        /*@ nullable */ Class<?> s = c.getSuperclass();
        boolean e = c.isEnum();
        boolean r = c.isRecord();
        /*@ nullable */ Object p = c.getPermittedSubclasses();
        boolean d = c.isSealed();
        //@ check !(e && r);
        //@ check e ==> s == Enum.class;
        //@ check c.isInterface() ==> s == null;
        //@ check (p != null) == d;
    }

    public static void arrays(Class<?> c) {
        //@ assume c != void.class;
        /*@ nullable */ Class<?> k = c.getComponentType();
        /*@ nullable */ Class<?> j = c.componentType();
        boolean a = c.isArray();
        //@ check (k != null) == a && j == k;
    }

    public static void arrayType(Class<?> c) {
        //@ assume c != void.class;
        try {
            Class<?> a = c.arrayType();
            /*@ nullable */ Class<?> k = a.getComponentType();
            boolean b = a.isArray();
            //@ check b && k == c;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void voidArray() {
        try {
            void.class.arrayType();
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void primitive() {
        /*@ nullable */ Class<?> s = int.class.getSuperclass();
        Class<?> h = int.class.getNestHost();
        /*@ nullable */ Object p = int.class.getPackage();
        //@ check s == null && h == int.class && p == null;
    }

    public static void constants(Class<?> c) {
        Object /*@ nullable */ [] v = c.getEnumConstants();
        RecordComponent /*@ nullable */ [] r = c.getRecordComponents();
        boolean e = c.isEnum();
        boolean q = c.isRecord();
        //@ check (v != null) == e && (r != null) == q;
    }

    public static void nest(Class<?> c) {
        Class<?> h = c.getNestHost();
        Class<?>[] m = c.getNestMembers();
        boolean b = c.isNestmateOf(c);
        //@ check h != null && m.length >= 1 && b;
    }

    public static void nullNestmate(Class<?> c, /*@ nullable */ Class<?> z) {
        //@ assume z == null;
        try {
            c.isNestmateOf(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void subclass(Class<?> c) {
        //@ assume Number.class.isAssignableFrom(c);
        Class<? extends Number> n = c.asSubclass(Number.class);
        //@ check (Object)n == c;
    }

    public static void notSubclass(Class<?> c) {
        //@ assume !Number.class.isAssignableFrom(c);
        try {
            c.asSubclass(Number.class);
            //@ unreachable;
        } catch (ClassCastException e) {
        }
    }

    public static void nullSubclass(Class<?> c, /*@ nullable */ Class<?> z) {
        //@ assume z == null;
        try {
            c.asSubclass(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
