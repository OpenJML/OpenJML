import java.net.*;

public class TestSocketException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String();
        construct_noargs();
        construct_String_Throwable();
        construct_Throwable();
        wrong_construct_String();
        wrong_construct_noargs();
        wrong_construct_String_Throwable();
        wrong_construct_Throwable();
        System.out.println("DONE");
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        SocketException e0 = new SocketException("m");
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        SocketException e1 = new SocketException((String) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
        java.io.IOException s = e0;
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        SocketException e0 = new SocketException();
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        SocketException e0 = new SocketException("m", c);
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        SocketException e1 = new SocketException((String) null, c);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == c;
        SocketException e2 = new SocketException("m", (Throwable) null);
        //@ check e2.getMessage() == "m";
        //@ check e2.getCause() == null;
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        SocketException e0 = new SocketException(c);
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        SocketException e1 = new SocketException((Throwable) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        SocketException e0 = new SocketException("m");
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        SocketException e1 = new SocketException((String) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
        java.io.IOException s = e0;
    }

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        SocketException e0 = new SocketException();
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        SocketException e0 = new SocketException("m", c);
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        SocketException e1 = new SocketException((String) null, c);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != c;
        SocketException e2 = new SocketException("m", (Throwable) null);
        //@ check e2.getMessage() != "m";
        //@ check e2.getCause() != null;
    }

    public static void wrong_construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        SocketException e0 = new SocketException(c);
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        SocketException e1 = new SocketException((Throwable) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }
}
