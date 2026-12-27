import java.nio.channels.*;

public class TestClosedChannelException {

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
        ClosedChannelException e0 = new ClosedChannelException();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        java.io.IOException s = e0;
    }

    public static void wrong_construct_noargs_1() {
        ClosedChannelException e0 = new ClosedChannelException();
        /*@ nullable */ String msg2 = e0.getMessage();
        //@ check msg2 != null;
    }

    public static void wrong_construct_noargs_2() {
        ClosedChannelException e0 = new ClosedChannelException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        ClosedChannelException e0 = new ClosedChannelException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }
}
