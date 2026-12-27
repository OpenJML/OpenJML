import java.util.*;

public class TestMissingFormatArgumentException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String();
        wrong_construct_String();
        System.out.println("DONE");
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        MissingFormatArgumentException e0 = new MissingFormatArgumentException("f");
        //@ check e0.getFormatSpecifier() == "f";
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        thrown = false;
        try { new MissingFormatArgumentException((String) null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
        IllegalFormatException s = e0;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        MissingFormatArgumentException e0 = new MissingFormatArgumentException("f");
        //@ check e0.getFormatSpecifier() != "f";
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2 == null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        thrown = false;
        try { new MissingFormatArgumentException((String) null); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
        IllegalFormatException s = e0;
    }
}
