import java.lang.reflect.*;
import java.util.*;

public class TestParameterizedType {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        parts(sample());
        System.out.println("DONE");
    }

    static class Lists<T extends Number> {
        public List<String> a;
        public T[] b;
        public List<? extends T> c;
        public Lists(List<String> a, T[] b, List<? extends T> c) { this.a = a; this.b = b; this.c = c; }
    }
    @org.jmlspecs.annotation.SkipEsc
    static ParameterizedType sample() {
        try {
            return (ParameterizedType)Lists.class.getField("a").getGenericType();
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }

    public static void parts(ParameterizedType g) {
        try {
            Type[] a = g.getActualTypeArguments();
            Type r = g.getRawType();
            /*@ nullable */ Type w = g.getOwnerType();
            //@ check r != null;
            //@ check a.length > 0 ==> a[0] != null;
        } catch (TypeNotPresentException | MalformedParameterizedTypeException e) {
        }
    }
}
