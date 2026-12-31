import javax.lang.model.element.*;

public class TestUnknownDirectiveException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Directive_Object(null, "object");
        construct_Directive_Object(null, null);
        System.out.println("DONE");
    }

    public static void construct_Directive_Object(/*@ nullable */ ModuleElement.Directive d, /*@ nullable */ Object p) {
        UnknownDirectiveException obj = new UnknownDirectiveException(d, p);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 != null;
        //@ check obj.getUnknownDirective() == d;
        //@ check obj.getArgument() == p;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }
}
