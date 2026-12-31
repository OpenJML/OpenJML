import javax.lang.model.type.*;

public class TestUnknownTypeException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_TypeMirror_Object(null, "object");
        construct_TypeMirror_Object(null, null);
        System.out.println("DONE");
    }

    public static void construct_TypeMirror_Object(/*@ nullable */ TypeMirror t, /*@ nullable */ Object p) {
        UnknownTypeException obj = new UnknownTypeException(t, p);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 != null;
        //@ check obj.getUnknownType() == t;
        //@ check obj.getArgument() == p;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }
}
