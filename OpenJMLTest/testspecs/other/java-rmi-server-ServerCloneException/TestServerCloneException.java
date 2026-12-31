import java.rmi.server.*;

public class TestServerCloneException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        construct_String_Exception();
        wrong_construct_String_Exception_1();
        wrong_construct_String_Exception_2();
        wrong_construct_String_Exception_3();
        wrong_construct_String_Exception_4();
        wrong_construct_String_Exception_5();
        assignDetail();
        wrong_assignDetail();
        System.out.println("DONE");
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        ServerCloneException e0 = new ServerCloneException("m");
        //@ check e0.detail == null;
        /*@ nullable */ String msg = e0.getMessage();
        //@ check msg != null && msg.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == null;
        ServerCloneException e1 = new ServerCloneException((String) null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 == null;
    }

    public static void construct_String_Exception() {
        Exception c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ServerCloneException e0 = new ServerCloneException("m", c);
        //@ check e0.detail == c;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        ServerCloneException e1 = new ServerCloneException("m", null);
        //@ check e1.getCause() == null;
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 != null && msg1.equals("m");
        CloneNotSupportedException s = e0;
    }

    public static void assignDetail() {
        Exception c = new RuntimeException();
        ServerCloneException e0 = new ServerCloneException("m");
        e0.detail = c;
        //@ check e0.getCause() == c;
    }

    public static void wrong_construct_String_1() {
        ServerCloneException e0 = new ServerCloneException("m");
        //@ check e0.detail != null;
    }

    public static void wrong_construct_String_2() {
        ServerCloneException e0 = new ServerCloneException("m");
        /*@ nullable */ String msg = e0.getMessage();
        //@ check !(msg != null && msg.equals("m"));
    }

    public static void wrong_construct_String_3() {
        ServerCloneException e0 = new ServerCloneException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        ServerCloneException e0 = new ServerCloneException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == null);
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        ServerCloneException e0 = new ServerCloneException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ServerCloneException e1 = new ServerCloneException((String) null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 != null;
    }

    public static void wrong_construct_String_Exception_1() {
        Exception c = new RuntimeException();
        ServerCloneException e0 = new ServerCloneException("m", c);
        //@ check e0.detail != c;
    }

    public static void wrong_construct_String_Exception_2() {
        Exception c = new RuntimeException();
        ServerCloneException e0 = new ServerCloneException("m", c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_String_Exception_3() {
        Exception c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ServerCloneException e0 = new ServerCloneException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_String_Exception_4() {
        Exception c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ServerCloneException e0 = new ServerCloneException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ServerCloneException e1 = new ServerCloneException("m", null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_Exception_5() {
        Exception c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ServerCloneException e0 = new ServerCloneException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ServerCloneException e1 = new ServerCloneException("m", null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check !(msg1 != null && msg1.equals("m"));
    }

    public static void wrong_assignDetail() {
        Exception c = new RuntimeException();
        ServerCloneException e0 = new ServerCloneException("m");
        e0.detail = c;
        //@ check e0.getCause() != c;
    }
}
