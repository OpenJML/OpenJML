import java.net.*;

public class TestHttpRetryException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_int();
        wrong_construct_String_int_1();
        wrong_construct_String_int_2();
        wrong_construct_String_int_3();
        wrong_construct_String_int_4();
        wrong_construct_String_int_5();
        wrong_construct_String_int_6();
        construct_String_int_String();
        wrong_construct_String_int_String_1();
        wrong_construct_String_int_String_2();
        wrong_construct_String_int_String_3();
        wrong_construct_String_int_String_4();
        wrong_construct_String_int_String_5();
        wrong_construct_String_int_String_6();
        nulls();
        wrong_nulls_1();
        wrong_nulls_2();
        wrong_nulls_3();
        System.out.println("DONE");
    }

    public static void construct_String_int() {
        HttpRetryException e = new HttpRetryException("m", 401);
        //@ check e.responseCode() == 401;
        //@ check e.getReason() == "m";
        //@ check e.getLocation() == null;
        //@ check e.getCause() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg.equals("m");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void construct_String_int_String() {
        HttpRetryException e = new HttpRetryException("m", 301, "u");
        //@ check e.responseCode() == 301;
        //@ check e.getReason() == "m";
        //@ check e.getLocation() == "u";
        //@ check e.getCause() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg.equals("m");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void nulls() {
        HttpRetryException e = new HttpRetryException(null, 0, null);
        //@ check e.getReason() == null;
        //@ check e.getLocation() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void wrong_construct_String_int_1() {
        HttpRetryException e = new HttpRetryException("m", 401);
        //@ check e.responseCode() != 401;
    }

    public static void wrong_construct_String_int_2() {
        HttpRetryException e = new HttpRetryException("m", 401);
        //@ check e.getReason() != "m";
    }

    public static void wrong_construct_String_int_3() {
        HttpRetryException e = new HttpRetryException("m", 401);
        //@ check e.getLocation() != null;
    }

    public static void wrong_construct_String_int_4() {
        HttpRetryException e = new HttpRetryException("m", 401);
        //@ check e.getCause() != null;
    }

    public static void wrong_construct_String_int_5() {
        HttpRetryException e = new HttpRetryException("m", 401);
        /*@ nullable */ String msg = e.getMessage();
        //@ check !(msg.equals("m"));
    }

    public static void wrong_construct_String_int_6() {
        HttpRetryException e = new HttpRetryException("m", 401);
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_construct_String_int_String_1() {
        HttpRetryException e = new HttpRetryException("m", 301, "u");
        //@ check e.responseCode() != 301;
    }

    public static void wrong_construct_String_int_String_2() {
        HttpRetryException e = new HttpRetryException("m", 301, "u");
        //@ check e.getReason() != "m";
    }

    public static void wrong_construct_String_int_String_3() {
        HttpRetryException e = new HttpRetryException("m", 301, "u");
        //@ check e.getLocation() != "u";
    }

    public static void wrong_construct_String_int_String_4() {
        HttpRetryException e = new HttpRetryException("m", 301, "u");
        //@ check e.getCause() != null;
    }

    public static void wrong_construct_String_int_String_5() {
        HttpRetryException e = new HttpRetryException("m", 301, "u");
        /*@ nullable */ String msg = e.getMessage();
        //@ check !(msg.equals("m"));
    }

    public static void wrong_construct_String_int_String_6() {
        HttpRetryException e = new HttpRetryException("m", 301, "u");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_nulls_1() {
        HttpRetryException e = new HttpRetryException(null, 0, null);
        //@ check e.getReason() != null;
    }

    public static void wrong_nulls_2() {
        HttpRetryException e = new HttpRetryException(null, 0, null);
        //@ check e.getLocation() != null;
    }

    public static void wrong_nulls_3() {
        HttpRetryException e = new HttpRetryException(null, 0, null);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
    }
}
