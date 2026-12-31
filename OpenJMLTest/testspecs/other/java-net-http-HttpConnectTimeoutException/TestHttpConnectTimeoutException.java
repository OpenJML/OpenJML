import java.net.http.*;

public class TestHttpConnectTimeoutException {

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
        HttpConnectTimeoutException e0 = new HttpConnectTimeoutException("m");
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        HttpConnectTimeoutException e1 = new HttpConnectTimeoutException((String) null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 == null;
        //@ check e1.getCause() == null;
        HttpTimeoutException s = e0;
    }

    public static void wrong_construct_String_1() {
        HttpConnectTimeoutException e0 = new HttpConnectTimeoutException("m");
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check !(msg0.equals("m"));
    }

    public static void wrong_construct_String_2() {
        HttpConnectTimeoutException e0 = new HttpConnectTimeoutException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        HttpConnectTimeoutException e0 = new HttpConnectTimeoutException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        HttpConnectTimeoutException e0 = new HttpConnectTimeoutException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        HttpConnectTimeoutException e1 = new HttpConnectTimeoutException((String) null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        HttpConnectTimeoutException e0 = new HttpConnectTimeoutException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        HttpConnectTimeoutException e1 = new HttpConnectTimeoutException((String) null);
        //@ check e1.getCause() != null;
    }
}
