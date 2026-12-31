import java.nio.file.attribute.*;

public class TestUserPrincipalNotFoundException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        wrong_construct_4();
        nullName();
        wrong_nullName();
        System.out.println("DONE");
    }

    public static void construct() {
        UserPrincipalNotFoundException e = new UserPrincipalNotFoundException("n");
        //@ check e.getName() == "n";
        //@ check e.getCause() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void nullName() {
        UserPrincipalNotFoundException e = new UserPrincipalNotFoundException(null);
        //@ check e.getName() == null;
    }

    public static void wrong_construct_1() {
        UserPrincipalNotFoundException e = new UserPrincipalNotFoundException("n");
        //@ check e.getName() != "n";
    }

    public static void wrong_construct_2() {
        UserPrincipalNotFoundException e = new UserPrincipalNotFoundException("n");
        //@ check e.getCause() != null;
    }

    public static void wrong_construct_3() {
        UserPrincipalNotFoundException e = new UserPrincipalNotFoundException("n");
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
    }

    public static void wrong_construct_4() {
        UserPrincipalNotFoundException e = new UserPrincipalNotFoundException("n");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_nullName() {
        UserPrincipalNotFoundException e = new UserPrincipalNotFoundException(null);
        //@ check e.getName() != null;
    }
}
