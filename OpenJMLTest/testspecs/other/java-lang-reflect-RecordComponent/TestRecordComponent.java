import java.lang.reflect.*;
import java.util.*;
import java.lang.annotation.Annotation;

public class TestRecordComponent {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(sample());
        annotations(sample());
        type(sample());
        System.out.println("DONE");
    }

    record Pair(int a, String b) { }
    @org.jmlspecs.annotation.SkipEsc
    static RecordComponent sample() {
        return Pair.class.getRecordComponents()[0];
    }

    public static void query(RecordComponent c) {
        String a = c.getName();
        String b = c.getName();
        Class<?> t = c.getType();
        /*@ nullable */ String g = c.getGenericSignature();
        Object x = c.getAnnotatedType();
        Method m = c.getAccessor();
        String s = c.toString();
        Class<?> r = c.getDeclaringRecord();
        //@ check a == b && m != null && s != null;
    }

    public static void annotations(RecordComponent c) {
        /*@ nullable */ Deprecated d = c.getAnnotation(Deprecated.class);
        boolean b = c.isAnnotationPresent(Deprecated.class);
        Annotation[] x = c.getAnnotations();
        Annotation[] y = c.getDeclaredAnnotations();
        /*@ nullable */ Deprecated e = c.getDeclaredAnnotation(Deprecated.class);
        Deprecated[] f = c.getAnnotationsByType(Deprecated.class);
        Deprecated[] g = c.getDeclaredAnnotationsByType(Deprecated.class);
        //@ check x.length > 0 ==> x != y;
        //@ check f.length > 0 ==> f != g;
    }

    public static void type(RecordComponent c) {
        try {
            Type a = c.getGenericType();
            //@ check a != null;
        } catch (GenericSignatureFormatError | TypeNotPresentException | MalformedParameterizedTypeException e) {
        }
    }
}
