import javax.lang.model.element.*;

public class TestUnknownElementException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Element_Object(null, "object");
        construct_Element_Object(null, null);
        System.out.println("DONE");
    }

    public static void construct_Element_Object(/*@ nullable */ Element e, /*@ nullable */ Object p) {
        UnknownElementException obj = new UnknownElementException(e, p);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 != null;
        //@ check obj.getUnknownElement() == e;
        //@ check obj.getArgument() == p;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }
}
