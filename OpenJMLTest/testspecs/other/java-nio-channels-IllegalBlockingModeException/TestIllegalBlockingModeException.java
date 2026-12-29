import java.nio.channels.*;

public class TestIllegalBlockingModeException {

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
        IllegalBlockingModeException e0 = new IllegalBlockingModeException();
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        IllegalStateException s = e0;
    }

    public static void wrong_construct_noargs_1() {
        IllegalBlockingModeException e0 = new IllegalBlockingModeException();
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0 != null;
    }

    public static void wrong_construct_noargs_2() {
        IllegalBlockingModeException e0 = new IllegalBlockingModeException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        IllegalBlockingModeException e0 = new IllegalBlockingModeException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }
}
