import java.net.*;

public class TestNoRouteToHostException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String();
        construct_noargs();
        wrong_construct_String();
        wrong_construct_noargs();
        System.out.println("DONE");
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        NoRouteToHostException e0 = new NoRouteToHostException("m");
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        NoRouteToHostException e1 = new NoRouteToHostException((String) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
        SocketException s = e0;
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        NoRouteToHostException e0 = new NoRouteToHostException();
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        NoRouteToHostException e0 = new NoRouteToHostException("m");
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        NoRouteToHostException e1 = new NoRouteToHostException((String) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
        SocketException s = e0;
    }

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        NoRouteToHostException e0 = new NoRouteToHostException();
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }
}
