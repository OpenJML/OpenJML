import java.lang.annotation.*;

public class TestIncompleteAnnotationException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Class_String(Override.class, "m");
        null_Class_String(Override.class, "m");
        System.out.println("DONE");
    }

    public static void construct_Class_String(Class<? extends Annotation> annotationType, String elementName) {
        IncompleteAnnotationException obj = new IncompleteAnnotationException(annotationType, elementName);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 != null;
        //@ check obj.annotationType() == annotationType;
        //@ check obj.elementName() == elementName;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void null_Class_String(Class<? extends Annotation> annotationType, String elementName) {
        boolean thrown = false;
        try { new IncompleteAnnotationException((Class<? extends Annotation>) null, elementName); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { new IncompleteAnnotationException(annotationType, (String) null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }
}
