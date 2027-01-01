import java.lang.reflect.*;
import java.util.*;
import java.lang.annotation.Annotation;

public class TestConstructorMore {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(sample());
        generic(sample());
        annotations(sample());
        create(sample());
        access(sample());
        System.out.println("DONE");
    }

    static class Box {
        public int n = 5;
        public static int count = 7;
        public String s = "a";
        public Box() { }
        public int twice(int k) { return k / 2; }
        public static void none() { }
    }
    @org.jmlspecs.annotation.SkipEsc
    static Constructor<Box> sample() {
        try {
            return Box.class.getConstructor();
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }

    public static void query(Constructor<Box> m) {
        int n = m.getParameterCount();
        Class<?>[] p = m.getParameterTypes();
        boolean c = m.isVarArgs();
        boolean d = m.isSynthetic();
        String s = m.toGenericString();
        Object a = m.getTypeParameters();
        Object b = m.getAnnotatedReturnType();
        /*@ nullable */ Object r = m.getAnnotatedReceiverType();
        Annotation[][] e = m.getParameterAnnotations();
        //@ check p.length == n && s != null && a != null && b != null;
    }

    public static void generic(Constructor<Box> m) {
        try {
            Type[] p = m.getGenericParameterTypes();
            Type[] e = m.getGenericExceptionTypes();
            Parameter[] q = m.getParameters();
            int n = m.getParameterCount();
            //@ check q.length == n;
        } catch (GenericSignatureFormatError | TypeNotPresentException | MalformedParameterizedTypeException | MalformedParametersException e) {
        }
    }

    public static void annotations(Constructor<Box> m) {
        /*@ nullable */ Deprecated d = m.getAnnotation(Deprecated.class);
        boolean b = m.isAnnotationPresent(Deprecated.class);
        Annotation[] x = m.getAnnotations();
        Annotation[] y = m.getDeclaredAnnotations();
        /*@ nullable */ Deprecated e = m.getDeclaredAnnotation(Deprecated.class);
        Deprecated[] f = m.getAnnotationsByType(Deprecated.class);
        Deprecated[] g = m.getDeclaredAnnotationsByType(Deprecated.class);
        //@ check x.length > 0 ==> x != y;
        //@ check f.length > 0 ==> f != g;
    }

    public static void create(Constructor<Box> m) {
        try {
            Box a = m.newInstance();
            Box b = m.newInstance();
            //@ check a != b;
        } catch (InstantiationException | IllegalAccessException | IllegalArgumentException | InvocationTargetException e) {
        }
    }

    public static void access(Constructor<Box> m) {
        try {
            m.setAccessible(true);
            boolean a = m.isAccessible();
            //@ check a;
        } catch (InaccessibleObjectException | SecurityException e) {
        }
    }
}
