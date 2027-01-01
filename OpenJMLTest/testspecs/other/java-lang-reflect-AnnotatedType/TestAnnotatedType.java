import java.lang.reflect.*;
import java.util.*;
import java.lang.annotation.Annotation;

public class TestAnnotatedType {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        type(sample());
        annotations(sample());
        owner(sample());
        System.out.println("DONE");
    }

    static class Lists<T extends Number> {
        public List<String> a;
        public T[] b;
        public List<? extends T> c;
        public Lists(List<String> a, T[] b, List<? extends T> c) { this.a = a; this.b = b; this.c = c; }
    }
    @org.jmlspecs.annotation.SkipEsc
    static AnnotatedType sample() {
        try {
            return Lists.class.getField("a").getAnnotatedType();
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }

    public static void type(AnnotatedType g) {
        Type a = g.getType();
        //@ check a != null;
    }

    public static void annotations(AnnotatedType k) {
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

    public static void owner(AnnotatedType g) {
        try {
            /*@ nullable */ AnnotatedType a = g.getAnnotatedOwnerType();
            boolean b = a == null || a != null;
            //@ check b;
        } catch (TypeNotPresentException | MalformedParameterizedTypeException e) {
        }
    }
}
