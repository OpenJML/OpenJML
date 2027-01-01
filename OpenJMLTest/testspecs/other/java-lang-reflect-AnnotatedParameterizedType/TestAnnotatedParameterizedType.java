import java.lang.reflect.*;
import java.util.*;

public class TestAnnotatedParameterizedType {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        parts(sample());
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
    static AnnotatedParameterizedType sample() {
        try {
            return (AnnotatedParameterizedType)Lists.class.getField("a").getAnnotatedType();
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }

    public static void parts(AnnotatedParameterizedType g) {
        AnnotatedType[] a = g.getAnnotatedActualTypeArguments();
        //@ check a.length > 0 ==> a[0] != null;
    }

    public static void owner(AnnotatedParameterizedType g) {
        try {
            /*@ nullable */ AnnotatedType a = g.getAnnotatedOwnerType();
            boolean b = a == null || a != null;
            //@ check b;
        } catch (TypeNotPresentException | MalformedParameterizedTypeException e) {
        }
    }
}
