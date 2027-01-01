import java.lang.reflect.*;
import java.util.*;

public class TestAnnotatedWildcardType {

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
    static AnnotatedWildcardType sample() {
        try {
            return (AnnotatedWildcardType)((AnnotatedParameterizedType)Lists.class.getField("c").getAnnotatedType()).getAnnotatedActualTypeArguments()[0];
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }

    public static void parts(AnnotatedWildcardType g) {
        AnnotatedType[] a = g.getAnnotatedUpperBounds();
        AnnotatedType[] b = g.getAnnotatedLowerBounds();
        //@ check a.length > 0 ==> a[0] != null;
        //@ check b.length > 0 ==> b[0] != null;
    }

    public static void owner(AnnotatedWildcardType g) {
        try {
            /*@ nullable */ AnnotatedType a = g.getAnnotatedOwnerType();
            boolean b = a == null || a != null;
            //@ check b;
        } catch (TypeNotPresentException | MalformedParameterizedTypeException e) {
        }
    }
}
