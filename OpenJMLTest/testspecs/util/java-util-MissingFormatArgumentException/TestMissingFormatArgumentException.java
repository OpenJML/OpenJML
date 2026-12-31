import java.util.*;

public class TestMissingFormatArgumentException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        message();
        wrong_message();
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

    public static void wrong_construct_String_1() {
        MissingFormatArgumentException e0 = new MissingFormatArgumentException("f");
        //@ check e0.getFormatSpecifier() != "f";
    }

    public static void wrong_construct_String_2() {
        MissingFormatArgumentException e0 = new MissingFormatArgumentException("f");
        /*@ nullable */ String msg2 = e0.getMessage();
        //@ check msg2 == null;
    }

    public static void wrong_construct_String_3() {
        MissingFormatArgumentException e0 = new MissingFormatArgumentException("f");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        MissingFormatArgumentException e0 = new MissingFormatArgumentException("f");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        MissingFormatArgumentException e0 = new MissingFormatArgumentException("f");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        thrown = false;
        try { new MissingFormatArgumentException((String) null); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void message() {
        MissingFormatArgumentException e0 = new MissingFormatArgumentException("f");
        String msg = e0.getMessage();
        //@ check msg.equals("Format specifier 'f'");
    }

    public static void wrong_message() {
        MissingFormatArgumentException e0 = new MissingFormatArgumentException("f");
        String msg = e0.getMessage();
        //@ check !msg.equals("Format specifier 'f'");
    }
}
