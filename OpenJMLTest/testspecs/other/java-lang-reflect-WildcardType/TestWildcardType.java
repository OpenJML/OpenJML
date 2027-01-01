import java.lang.reflect.*;
import java.util.*;

public class TestWildcardType {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        bounds(sample());
        System.out.println("DONE");
    }

    static class Lists<T extends Number> {
        public List<String> a;
        public T[] b;
        public List<? extends T> c;
        public Lists(List<String> a, T[] b, List<? extends T> c) { this.a = a; this.b = b; this.c = c; }
    }
    @org.jmlspecs.annotation.SkipEsc
    static WildcardType sample() {
        try {
            return (WildcardType)((ParameterizedType)Lists.class.getField("c").getGenericType()).getActualTypeArguments()[0];
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }

    public static void bounds(WildcardType g) {
        try {
            Type[] a = g.getUpperBounds();
            Type[] b = g.getLowerBounds();
            //@ check a.length >= 1 && a[0] != null;
            //@ check b.length > 0 ==> b[0] != null;
        } catch (TypeNotPresentException | MalformedParameterizedTypeException e) {
        }
    }
}
