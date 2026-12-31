import java.rmi.*;

public class TestRemoteException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        wrong_construct_4();
        construct_String();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        construct_String_Throwable();
        wrong_construct_String_Throwable_1();
        wrong_construct_String_Throwable_2();
        wrong_construct_String_Throwable_3();
        wrong_construct_String_Throwable_4();
        wrong_construct_String_Throwable_5();
        assignDetail();
        wrong_assignDetail();
        System.out.println("DONE");
    }

    public static void construct() {
        Throwable c2 = new RuntimeException();
        RemoteException e0 = new RemoteException();
        //@ check e0.detail == null;
        /*@ nullable */ String msg = e0.getMessage();
        //@ check msg == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == null;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        RemoteException e0 = new RemoteException("m");
        //@ check e0.detail == null;
        /*@ nullable */ String msg = e0.getMessage();
        //@ check msg != null && msg.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == null;
        RemoteException e1 = new RemoteException((String) null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 == null;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RemoteException e0 = new RemoteException("m", c);
        //@ check e0.detail == c;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        RemoteException e1 = new RemoteException("m", null);
        //@ check e1.getCause() == null;
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 != null && msg1.equals("m");
        java.io.IOException s = e0;
    }

    public static void assignDetail() {
        Throwable c = new RuntimeException();
        RemoteException e0 = new RemoteException("m");
        e0.detail = c;
        //@ check e0.getCause() == c;
    }

    public static void wrong_construct_1() {
        RemoteException e0 = new RemoteException();
        //@ check e0.detail != null;
    }

    public static void wrong_construct_2() {
        RemoteException e0 = new RemoteException();
        /*@ nullable */ String msg = e0.getMessage();
        //@ check msg != null;
    }

    public static void wrong_construct_3() {
        RemoteException e0 = new RemoteException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_4() {
        Throwable c2 = new RuntimeException();
        RemoteException e0 = new RemoteException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == null);
    }

    public static void wrong_construct_String_1() {
        RemoteException e0 = new RemoteException("m");
        //@ check e0.detail != null;
    }

    public static void wrong_construct_String_2() {
        RemoteException e0 = new RemoteException("m");
        /*@ nullable */ String msg = e0.getMessage();
        //@ check !(msg != null && msg.equals("m"));
    }

    public static void wrong_construct_String_3() {
        RemoteException e0 = new RemoteException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        RemoteException e0 = new RemoteException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == null);
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        RemoteException e0 = new RemoteException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RemoteException e1 = new RemoteException((String) null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 != null;
    }

    public static void wrong_construct_String_Throwable_1() {
        Throwable c = new RuntimeException();
        RemoteException e0 = new RemoteException("m", c);
        //@ check e0.detail != c;
    }

    public static void wrong_construct_String_Throwable_2() {
        Throwable c = new RuntimeException();
        RemoteException e0 = new RemoteException("m", c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RemoteException e0 = new RemoteException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_String_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RemoteException e0 = new RemoteException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RemoteException e1 = new RemoteException("m", null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RemoteException e0 = new RemoteException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RemoteException e1 = new RemoteException("m", null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check !(msg1 != null && msg1.equals("m"));
    }

    public static void wrong_assignDetail() {
        Throwable c = new RuntimeException();
        RemoteException e0 = new RemoteException("m");
        e0.detail = c;
        //@ check e0.getCause() != c;
    }
}
