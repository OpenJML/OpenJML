import java.lang.reflect.*;
import java.util.*;
import java.lang.annotation.Annotation;

public class TestExecutable {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(sample());
        annotated(sample());
        annotations(sample());
        generic(sample());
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
    static Executable sample() {
        try {
            return Box.class.getMethod("twice", int.class);
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }

    public static void query(Executable m) {
        String a = m.getName();
        String b = m.getName();
        int n = m.getParameterCount();
        Class<?>[] p = m.getParameterTypes();
        Class<?>[] x = m.getExceptionTypes();
        TypeVariable<?>[] t = m.getTypeParameters();
        int k = m.getModifiers();
        Class<?> c = m.getDeclaringClass();
        boolean v = m.isVarArgs();
        boolean s = m.isSynthetic();
        Object f = m.accessFlags();
        String g = m.toGenericString();
        //@ check a == b && p.length == n && 0 <= n <= 255 && 0 <= k <= 65535;
    }

    public static void annotated(Executable m) {
        Annotation[][] a = m.getParameterAnnotations();
        AnnotatedType r = m.getAnnotatedReturnType();
        /*@ nullable */ AnnotatedType c = m.getAnnotatedReceiverType();
        AnnotatedType[] p = m.getAnnotatedParameterTypes();
        AnnotatedType[] x = m.getAnnotatedExceptionTypes();
        //@ check r != null;
        //@ check p.length > 0 ==> p[0] != null;
    }

    public static void annotations(Executable k) {
        /*@ nullable */ Deprecated d = k.getAnnotation(Deprecated.class);
        boolean b = k.isAnnotationPresent(Deprecated.class);
        Annotation[] x = k.getAnnotations();
        Annotation[] y = k.getDeclaredAnnotations();
        /*@ nullable */ Deprecated e = k.getDeclaredAnnotation(Deprecated.class);
        Deprecated[] f = k.getAnnotationsByType(Deprecated.class);
        Deprecated[] g = k.getDeclaredAnnotationsByType(Deprecated.class);
        //@ check x.length > 0 ==> x != y;
        //@ check f.length > 0 ==> f != g;
    }

    public static void generic(Executable m) {
        try {
            Type[] p = m.getGenericParameterTypes();
            Type[] x = m.getGenericExceptionTypes();
            Parameter[] q = m.getParameters();
            int n = m.getParameterCount();
            //@ check q.length == n;
            //@ check p.length > 0 ==> p[0] != null;
        } catch (GenericSignatureFormatError | TypeNotPresentException | MalformedParameterizedTypeException | MalformedParametersException e) {
        }
    }
}
