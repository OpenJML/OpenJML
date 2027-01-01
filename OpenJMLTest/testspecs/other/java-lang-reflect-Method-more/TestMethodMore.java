import java.lang.reflect.*;
import java.util.*;
import java.lang.annotation.Annotation;

public class TestMethodMore {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(sample());
        types(sample());
        generic(sample());
        annotations(sample());
        invoke(sample(), new Box());
        invokeNull(sample());
        access(sample());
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
    static Method sample() {
        try {
            return Box.class.getMethod("twice", int.class);
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }

    public static void query(Method m) {
        int n = m.getParameterCount();
        Class<?>[] p = m.getParameterTypes();
        int k = m.getModifiers();
        boolean a = m.isDefault();
        boolean b = m.isBridge();
        boolean c = m.isVarArgs();
        boolean d = m.isSynthetic();
        String s = m.toGenericString();
        boolean u = Modifier.isPublic(k);
        //@ check p.length == n && 0 <= k <= 65535 && s != null;
        //@ check a ==> u;
    }

    public static void types(Method m) {
        Object a = m.getTypeParameters();
        Object b = m.getAnnotatedReturnType();
        Annotation[][] c = m.getParameterAnnotations();
        Object d = m.accessFlags();
        //@ check a != null && b != null && d != null;
    }

    public static void generic(Method m) {
        try {
            Type r = m.getGenericReturnType();
            Type[] p = m.getGenericParameterTypes();
            Type[] e = m.getGenericExceptionTypes();
            Parameter[] q = m.getParameters();
            int n = m.getParameterCount();
            /*@ nullable */ Object v = m.getDefaultValue();
            //@ check r != null && q.length == n;
        } catch (GenericSignatureFormatError | TypeNotPresentException | MalformedParameterizedTypeException | MalformedParametersException e) {
        }
    }

    public static void annotations(Method m) {
        /*@ nullable */ Deprecated d = m.getAnnotation(Deprecated.class);
        boolean b = m.isAnnotationPresent(Deprecated.class);
        Annotation[] x = m.getAnnotations();
        Annotation[] y = m.getDeclaredAnnotations();
        /*@ nullable */ Deprecated e = m.getDeclaredAnnotation(Deprecated.class);
        Deprecated[] f = m.getAnnotationsByType(Deprecated.class);
        Deprecated[] g = m.getDeclaredAnnotationsByType(Deprecated.class);
        //@ check x.length > 0 ==> x != y;
        //@ check f.length > 0 ==> f != g;
    }

    public static void invoke(Method m, Box x) {
        try {
            /*@ nullable */ Object r = m.invoke(x, 3);
            boolean i = r instanceof Integer;
            //@ check m.getReturnType() == int.class ==> i;
        } catch (IllegalAccessException | IllegalArgumentException | InvocationTargetException e) {
        }
    }

    public static void invokeNull(Method m) {
        //@ assume !Modifier.isStatic(m.getModifiers());
        try {
            m.invoke(null, 3);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalAccessException | IllegalArgumentException | InvocationTargetException e) {
        }
    }

    public static void access(Method m) {
        try {
            m.setAccessible(true);
            boolean a = m.isAccessible();
            //@ check a;
        } catch (InaccessibleObjectException | SecurityException e) {
        }
    }
}
