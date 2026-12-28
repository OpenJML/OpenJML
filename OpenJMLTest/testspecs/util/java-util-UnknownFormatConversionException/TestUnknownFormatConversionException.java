import java.util.*;

public class TestUnknownFormatConversionException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        System.out.println("DONE");
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        UnknownFormatConversionException e0 = new UnknownFormatConversionException("f");
        //@ check e0.getConversion() == "f";
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        thrown = false;
        try { new UnknownFormatConversionException((String) null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
        IllegalFormatException s = e0;
    }

    public static void wrong_construct_String_1() {
        UnknownFormatConversionException e0 = new UnknownFormatConversionException("f");
        //@ check e0.getConversion() != "f";
    }

    public static void wrong_construct_String_2() {
        UnknownFormatConversionException e0 = new UnknownFormatConversionException("f");
        /*@ nullable */ String msg2 = e0.getMessage();
        //@ check msg2 == null;
    }

    public static void wrong_construct_String_3() {
        UnknownFormatConversionException e0 = new UnknownFormatConversionException("f");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        UnknownFormatConversionException e0 = new UnknownFormatConversionException("f");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        UnknownFormatConversionException e0 = new UnknownFormatConversionException("f");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        thrown = false;
        try { new UnknownFormatConversionException((String) null); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
    }
}
