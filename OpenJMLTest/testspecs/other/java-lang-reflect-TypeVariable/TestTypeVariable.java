import java.lang.reflect.*;
import java.util.*;

public class TestTypeVariable {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        parts(Lists.class.getTypeParameters()[0]);
        System.out.println("DONE");
    }

    static class Lists<T extends Number> {
        public List<String> a;
        public T[] b;
        public List<? extends T> c;
        public Lists(List<String> a, T[] b, List<? extends T> c) { this.a = a; this.b = b; this.c = c; }
    }

    public static void parts(TypeVariable<Class<Lists>> g) {
        try {
            Type[] a = g.getBounds();
            String n = g.getName();
            String m = g.getName();
            Object d = g.getGenericDeclaration();
            AnnotatedType[] b = g.getAnnotatedBounds();
            //@ check a.length >= 1 && a[0] != null && n == m && d != null;
        } catch (TypeNotPresentException | MalformedParameterizedTypeException e) {
        }
    }
}
