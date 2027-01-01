import java.lang.reflect.*;
import java.util.*;
import java.lang.annotation.Annotation;

public class TestAccessibleObject {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        settings(sample());
        access(sample());
        annotations(sample());
        nullArray(null);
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
    static AccessibleObject sample() {
        try {
            return Box.class.getField("n");
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }

    public static void settings(AccessibleObject a) {
        try {
            boolean t = a.trySetAccessible();
            boolean b = a.isAccessible();
            //@ check t ==> b;
            AccessibleObject.setAccessible(new AccessibleObject[]{a}, true);
        } catch (InaccessibleObjectException | SecurityException e) {
        }
    }

    public static void access(AccessibleObject a) {
        try {
            boolean b = a.canAccess(new Box());
            boolean c = b || !b;
            //@ check c;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void annotations(AccessibleObject a) {
        /*@ nullable */ Deprecated d = a.getAnnotation(Deprecated.class);
        boolean b = a.isAnnotationPresent(Deprecated.class);
        Annotation[] x = a.getAnnotations();
        Annotation[] y = a.getDeclaredAnnotations();
        /*@ nullable */ Deprecated e = a.getDeclaredAnnotation(Deprecated.class);
        Deprecated[] f = a.getAnnotationsByType(Deprecated.class);
        Deprecated[] g = a.getDeclaredAnnotationsByType(Deprecated.class);
        //@ check x.length > 0 ==> x != y;
        //@ check f.length > 0 ==> f != g;
    }

    public static void nullArray(AccessibleObject /*@ nullable */ [] a) {
        //@ assume a == null;
        try {
            AccessibleObject.setAccessible(a, true);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (InaccessibleObjectException | SecurityException e) {
        }
    }
}
