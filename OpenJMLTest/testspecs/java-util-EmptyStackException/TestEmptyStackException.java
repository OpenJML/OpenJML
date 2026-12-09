import java.util.*;

public class TestEmptyStackException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        wrong_construct_noargs();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        EmptyStackException e0 = new EmptyStackException();
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        RuntimeException s = e0;
    }

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        EmptyStackException e0 = new EmptyStackException();
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        RuntimeException s = e0;
    }
}
