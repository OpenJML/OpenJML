import java.lang.reflect.*;
import java.util.*;
import java.lang.annotation.Annotation;

public class TestParameter {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(sample());
        annotations(sample());
        type(sample());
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
    static Parameter sample() {
        try {
            return Box.class.getMethod("twice", int.class).getParameters()[0];
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }

    public static void query(Parameter p) {
        String a = p.getName();
        String b = p.getName();
        boolean n = p.isNamePresent();
        Executable e = p.getDeclaringExecutable();
        int k = p.getModifiers();
        Object f = p.accessFlags();
        Class<?> c = p.getType();
        Object t = p.getAnnotatedType();
        boolean i = p.isImplicit();
        boolean s = p.isSynthetic();
        boolean v = p.isVarArgs();
        boolean q = p.equals(p);
        int h = p.hashCode();
        String r = p.toString();
        //@ check a == b && 0 <= k <= 65535 && e != null && r != null;
    }

    public static void annotations(Parameter p) {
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

    public static void type(Parameter p) {
        try {
            Type a = p.getParameterizedType();
            //@ check a != null;
        } catch (GenericSignatureFormatError | TypeNotPresentException | MalformedParameterizedTypeException e) {
        }
    }
}
