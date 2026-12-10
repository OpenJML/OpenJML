import java.util.*;

public class TestUnknownFormatConversionException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String();
        wrong_construct_String();
        System.out.println("DONE");
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        UnknownFormatConversionException e0 = new UnknownFormatConversionException("f");
        //@ check e0.getConversion() == "f";
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        thrown = false;
        try { new UnknownFormatConversionException((String) null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
        IllegalFormatException s = e0;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        UnknownFormatConversionException e0 = new UnknownFormatConversionException("f");
        //@ check e0.getConversion() != "f";
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        thrown = false;
        try { new UnknownFormatConversionException((String) null); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
        IllegalFormatException s = e0;
    }
}
