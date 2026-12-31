import java.lang.reflect.*;
import java.util.*;
import java.lang.annotation.Annotation;

public class TestAnnotatedElement {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        annotations(String.class);
        nullClass(String.class, null);
        System.out.println("DONE");
    }

    public static void annotations(AnnotatedElement p) {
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

    public static void nullClass(AnnotatedElement p, /*@ nullable */ Class<Deprecated> c) {
        //@ assume c == null;
        try {
            p.getAnnotation(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
