import java.lang.annotation.*;
import java.lang.reflect.Method;

public class TestAnnotationTypeMismatchException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Method_String(Object.class.getMethods()[0], "m");
        construct_Method_String(null, "m");
        construct_Method_String(Object.class.getMethods()[0], null);
        System.out.println("DONE");
    }

    public static void construct_Method_String(/*@ nullable */ Method element, /*@ nullable */ String foundType) {
        AnnotationTypeMismatchException obj = new AnnotationTypeMismatchException(element, foundType);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 != null;
        //@ check obj.element() == element;
        //@ check obj.foundType() == foundType;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }
}
