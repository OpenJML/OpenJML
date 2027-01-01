import javax.lang.model.element.*;

public class TestUnknownAnnotationValueException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_AnnotationValue_Object(null, "object");
        construct_AnnotationValue_Object(null, null);
        System.out.println("DONE");
    }

    public static void construct_AnnotationValue_Object(/*@ nullable */ AnnotationValue av, /*@ nullable */ Object p) {
        UnknownAnnotationValueException obj = new UnknownAnnotationValueException(av, p);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 != null;
        //@ check obj.getUnknownAnnotationValue() == av;
        //@ check obj.getArgument() == p;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }
}
