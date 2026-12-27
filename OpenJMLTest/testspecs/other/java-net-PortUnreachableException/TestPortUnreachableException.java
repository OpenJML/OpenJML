import java.net.*;

public class TestPortUnreachableException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String();
        construct_noargs();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        wrong_construct_noargs_1();
        wrong_construct_noargs_2();
        wrong_construct_noargs_3();
        System.out.println("DONE");
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        PortUnreachableException e0 = new PortUnreachableException("m");
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        PortUnreachableException e1 = new PortUnreachableException((String) null);
        /*@ nullable */ String msg2 = e1.getMessage(); //@ check msg2 == null;
        //@ check e1.getCause() == null;
        SocketException s = e0;
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        PortUnreachableException e0 = new PortUnreachableException();
        /*@ nullable */ String msg3 = e0.getMessage(); //@ check msg3 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void wrong_construct_String_1() {
        PortUnreachableException e0 = new PortUnreachableException("m");
        /*@ nullable */ String msg4 = e0.getMessage();
        //@ check !msg4.equals("m");
    }

    public static void wrong_construct_String_2() {
        PortUnreachableException e0 = new PortUnreachableException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        PortUnreachableException e0 = new PortUnreachableException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        PortUnreachableException e0 = new PortUnreachableException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        PortUnreachableException e1 = new PortUnreachableException((String) null);
        /*@ nullable */ String msg5 = e1.getMessage();
        //@ check msg5 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        PortUnreachableException e0 = new PortUnreachableException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        PortUnreachableException e1 = new PortUnreachableException((String) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_noargs_1() {
        PortUnreachableException e0 = new PortUnreachableException();
        /*@ nullable */ String msg6 = e0.getMessage();
        //@ check msg6 != null;
    }

    public static void wrong_construct_noargs_2() {
        PortUnreachableException e0 = new PortUnreachableException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        PortUnreachableException e0 = new PortUnreachableException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }
}
