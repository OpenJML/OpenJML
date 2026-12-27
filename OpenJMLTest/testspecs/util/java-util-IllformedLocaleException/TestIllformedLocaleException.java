import java.util.*;

public class TestIllformedLocaleException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_all();
        wrong_construct_all_1();
        wrong_construct_all_2();
        wrong_construct_all_3();
        wrong_construct_all_4();
        wrong_construct_all_5();
        wrong_construct_all_6();
        wrong_construct_all_7();
        wrong_construct_all_8();
        wrong_construct_all_9();
        wrong_construct_all_10();
        wrong_construct_all_11();
        System.out.println("DONE");
    }

    public static void construct_all() {
        Throwable c2 = new RuntimeException();
        IllformedLocaleException e0 = new IllformedLocaleException();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getErrorIndex() == -1;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        IllformedLocaleException e1 = new IllformedLocaleException("m");
        /*@ nullable */ String msg2 = e1.getMessage(); //@ check msg2.equals("m");
        //@ check e1.getErrorIndex() == -1;
        IllformedLocaleException e2 = new IllformedLocaleException((String) null);
        /*@ nullable */ String msg3 = e2.getMessage(); //@ check msg3 == null;
        IllformedLocaleException e3 = new IllformedLocaleException("m", 5);
        /*@ nullable */ String msg4 = e3.getMessage(); //@ check msg4 != null;
        //@ check e3.getErrorIndex() == 5;
        //@ check e3.getCause() == null;
        IllformedLocaleException e4 = new IllformedLocaleException(null, 5);
        /*@ nullable */ String msg5 = e4.getMessage(); //@ check msg5 != null;
        RuntimeException s = e0;
    }

    public static void wrong_construct_all_1() {
        IllformedLocaleException e0 = new IllformedLocaleException();
        /*@ nullable */ String msg6 = e0.getMessage();
        //@ check msg6 != null;
    }

    public static void wrong_construct_all_2() {
        IllformedLocaleException e0 = new IllformedLocaleException();
        //@ check !(e0.getErrorIndex() == -1);
    }

    public static void wrong_construct_all_3() {
        IllformedLocaleException e0 = new IllformedLocaleException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_all_4() {
        Throwable c2 = new RuntimeException();
        IllformedLocaleException e0 = new IllformedLocaleException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_all_5() {
        Throwable c2 = new RuntimeException();
        IllformedLocaleException e0 = new IllformedLocaleException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        IllformedLocaleException e1 = new IllformedLocaleException("m");
        /*@ nullable */ String msg7 = e1.getMessage();
        //@ check !msg7.equals("m");
    }

    public static void wrong_construct_all_6() {
        Throwable c2 = new RuntimeException();
        IllformedLocaleException e0 = new IllformedLocaleException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        IllformedLocaleException e1 = new IllformedLocaleException("m");
        //@ check !(e1.getErrorIndex() == -1);
    }

    public static void wrong_construct_all_7() {
        Throwable c2 = new RuntimeException();
        IllformedLocaleException e0 = new IllformedLocaleException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        IllformedLocaleException e2 = new IllformedLocaleException((String) null);
        /*@ nullable */ String msg8 = e2.getMessage();
        //@ check msg8 != null;
    }

    public static void wrong_construct_all_8() {
        Throwable c2 = new RuntimeException();
        IllformedLocaleException e0 = new IllformedLocaleException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        IllformedLocaleException e3 = new IllformedLocaleException("m", 5);
        /*@ nullable */ String msg9 = e3.getMessage();
        //@ check msg9 == null;
    }

    public static void wrong_construct_all_9() {
        Throwable c2 = new RuntimeException();
        IllformedLocaleException e0 = new IllformedLocaleException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        IllformedLocaleException e3 = new IllformedLocaleException("m", 5);
        //@ check e3.getErrorIndex() != 5;
    }

    public static void wrong_construct_all_10() {
        Throwable c2 = new RuntimeException();
        IllformedLocaleException e0 = new IllformedLocaleException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        IllformedLocaleException e3 = new IllformedLocaleException("m", 5);
        //@ check e3.getCause() != null;
    }

    public static void wrong_construct_all_11() {
        Throwable c2 = new RuntimeException();
        IllformedLocaleException e0 = new IllformedLocaleException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        IllformedLocaleException e4 = new IllformedLocaleException(null, 5);
        /*@ nullable */ String msg10 = e4.getMessage();
        //@ check msg10 == null;
    }
}
