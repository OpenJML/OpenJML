import java.nio.channels.*;

public class TestUnresolvedAddressException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        wrong_construct_noargs_1();
        wrong_construct_noargs_2();
        wrong_construct_noargs_3();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        UnresolvedAddressException e0 = new UnresolvedAddressException();
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        IllegalArgumentException s = e0;
    }

    public static void wrong_construct_noargs_1() {
        UnresolvedAddressException e0 = new UnresolvedAddressException();
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0 != null;
    }

    public static void wrong_construct_noargs_2() {
        UnresolvedAddressException e0 = new UnresolvedAddressException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        UnresolvedAddressException e0 = new UnresolvedAddressException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }
}
