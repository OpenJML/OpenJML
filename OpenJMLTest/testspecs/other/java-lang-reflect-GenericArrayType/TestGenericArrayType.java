import java.lang.reflect.*;
import java.util.*;

public class TestGenericArrayType {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        component(sample());
        System.out.println("DONE");
    }

    static class Lists<T extends Number> {
        public List<String> a;
        public T[] b;
        public List<? extends T> c;
        public Lists(List<String> a, T[] b, List<? extends T> c) { this.a = a; this.b = b; this.c = c; }
    }
    @org.jmlspecs.annotation.SkipEsc
    static GenericArrayType sample() {
        try {
            return (GenericArrayType)Lists.class.getField("b").getGenericType();
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }

    public static void component(GenericArrayType g) {
        try {
            Type a = g.getGenericComponentType();
            String s = g.getTypeName();
            //@ check a != null && s != null;
        } catch (TypeNotPresentException | MalformedParameterizedTypeException e) {
        }
    }
}
