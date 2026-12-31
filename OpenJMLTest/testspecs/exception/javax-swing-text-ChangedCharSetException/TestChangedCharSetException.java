import javax.swing.text.*;

public class TestChangedCharSetException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_boolean("m", true);
        construct_String_boolean(null, true);
        System.out.println("DONE");
    }

    public static void construct_String_boolean(/*@ nullable */ String charSetSpec, boolean charSetKey) {
        ChangedCharSetException obj = new ChangedCharSetException(charSetSpec, charSetKey);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //@ check obj.getCharSetSpec() == charSetSpec;
        //@ check obj.keyEqualsCharSet() == charSetKey;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }
}
