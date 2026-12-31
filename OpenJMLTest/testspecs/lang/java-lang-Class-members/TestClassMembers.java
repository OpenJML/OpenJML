import java.lang.*;
import java.util.*;
import java.lang.reflect.*;
import java.lang.annotation.Annotation;

public class TestClassMembers {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        members(String.class);
        declared(String.class);
        field(String.class);
        method(String.class);
        nullField(String.class, null);
        nullDeclaredField(String.class, null);
        nullMethod(String.class, null);
        nullDeclaredMethod(String.class, null);
        enclosing(String.class);
        types(String.class);
        generic(String.class);
        annotations(String.class);
        System.out.println("DONE");
    }

    public static void members(Class<?> c) {
        Field[] f = c.getFields();
        Method[] m = c.getMethods();
        Constructor<?>[] k = c.getConstructors();
        Class<?>[] n = c.getClasses();
        //@ check f.length > 0 ==> f[0] != null;
        //@ check m.length > 0 ==> m[0] != null;
        //@ check k.length > 0 ==> k[0] != null;
        //@ check n.length > 0 ==> n[0] != null;
    }

    public static void declared(Class<?> c) {
        Field[] f = c.getDeclaredFields();
        Method[] m = c.getDeclaredMethods();
        Constructor<?>[] k = c.getDeclaredConstructors();
        Class<?>[] n = c.getDeclaredClasses();
        //@ check f.length > 0 ==> f[0] != null;
        //@ check m.length > 0 ==> m[0] != null;
        //@ check k.length > 0 ==> k[0] != null;
        //@ check n.length > 0 ==> n[0] != null;
    }

    public static void field(Class<?> c) {
        try {
            Field f = c.getField("CASE_INSENSITIVE_ORDER");
            Field g = c.getDeclaredField("CASE_INSENSITIVE_ORDER");
            boolean b = g.getName().equals("CASE_INSENSITIVE_ORDER");
            //@ check b;
        } catch (NoSuchFieldException e) {
        }
    }

    public static void method(Class<?> c) {
        try {
            Method f = c.getMethod("length");
            Method g = c.getDeclaredMethod("length");
            Object k = c.getConstructor();
            Object l = c.getDeclaredConstructor();
            boolean b = g.getName().equals("length");
            //@ check b;
        } catch (NoSuchMethodException e) {
        }
    }

    public static void nullField(Class<?> c, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            c.getField(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (NoSuchFieldException e) {
        }
    }

    public static void nullDeclaredField(Class<?> c, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            c.getDeclaredField(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (NoSuchFieldException e) {
        }
    }

    public static void nullMethod(Class<?> c, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            c.getMethod(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (NoSuchMethodException e) {
        }
    }

    public static void nullDeclaredMethod(Class<?> c, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            c.getDeclaredMethod(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (NoSuchMethodException e) {
        }
    }

    public static void enclosing(Class<?> c) {
        /*@ nullable */ Method m = c.getEnclosingMethod();
        /*@ nullable */ Constructor<?> k = c.getEnclosingConstructor();
        /*@ nullable */ Class<?> e = c.getEnclosingClass();
        /*@ nullable */ Class<?> d = c.getDeclaringClass();
        boolean q = c.isMemberClass();
        //@ check q ==> d != null;
    }

    public static void types(Class<?> c) {
        Class<?>[] i = c.getInterfaces();
        TypeVariable<?>[] v = c.getTypeParameters();
        /*@ nullable */ AnnotatedType a = c.getAnnotatedSuperclass();
        AnnotatedType[] b = c.getAnnotatedInterfaces();
        Object f = c.accessFlags();
        //@ check i.length > 0 ==> i[0] != null;
        //@ check v.length > 0 ==> v[0] != null;
        //@ check b.length > 0 ==> b[0] != null;
    }

    public static void generic(Class<?> c) {
        try {
            /*@ nullable */ Type s = c.getGenericSuperclass();
            Type[] i = c.getGenericInterfaces();
            /*@ nullable */ Object r = c.getSuperclass();
            //@ check (s == null) == (r == null);
            //@ check i.length > 0 ==> i[0] != null;
        } catch (GenericSignatureFormatError | TypeNotPresentException | MalformedParameterizedTypeException e) {
        }
    }

    public static void annotations(Class<?> c) {
        /*@ nullable */ Deprecated d = c.getAnnotation(Deprecated.class);
        boolean b = c.isAnnotationPresent(Deprecated.class);
        Annotation[] x = c.getAnnotations();
        Annotation[] y = c.getDeclaredAnnotations();
        /*@ nullable */ Deprecated e = c.getDeclaredAnnotation(Deprecated.class);
        Deprecated[] f = c.getAnnotationsByType(Deprecated.class);
        Deprecated[] g = c.getDeclaredAnnotationsByType(Deprecated.class);
        //@ check x.length > 0 ==> x != y;
        //@ check f.length > 0 ==> f != g;
    }
}
