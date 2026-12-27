import java.io.*;

public class TestFileNotFoundException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        wrong_construct_noargs_1();
        wrong_construct_noargs_2();
        wrong_construct_noargs_3();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        FileNotFoundException e0 = new FileNotFoundException();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        IOException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        FileNotFoundException e0 = new FileNotFoundException("m");
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        FileNotFoundException e1 = new FileNotFoundException((String) null);
        /*@ nullable */ String msg3 = e1.getMessage(); //@ check msg3 == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_noargs_1() {
        FileNotFoundException e0 = new FileNotFoundException();
        /*@ nullable */ String msg4 = e0.getMessage();
        //@ check msg4 != null;
    }

    public static void wrong_construct_noargs_2() {
        FileNotFoundException e0 = new FileNotFoundException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        FileNotFoundException e0 = new FileNotFoundException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_1() {
        FileNotFoundException e0 = new FileNotFoundException("m");
        /*@ nullable */ String msg5 = e0.getMessage();
        //@ check !msg5.equals("m");
    }

    public static void wrong_construct_String_2() {
        FileNotFoundException e0 = new FileNotFoundException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        FileNotFoundException e0 = new FileNotFoundException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        FileNotFoundException e0 = new FileNotFoundException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        FileNotFoundException e1 = new FileNotFoundException((String) null);
        /*@ nullable */ String msg6 = e1.getMessage();
        //@ check msg6 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        FileNotFoundException e0 = new FileNotFoundException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        FileNotFoundException e1 = new FileNotFoundException((String) null);
        //@ check e1.getCause() != null;
    }
}
