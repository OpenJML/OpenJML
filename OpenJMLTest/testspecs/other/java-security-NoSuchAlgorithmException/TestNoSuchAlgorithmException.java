import java.security.*;

public class TestNoSuchAlgorithmException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        construct_String_Throwable();
        construct_Throwable();
        wrong_construct_noargs_1();
        wrong_construct_noargs_2();
        wrong_construct_noargs_3();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        wrong_construct_String_Throwable_1();
        wrong_construct_String_Throwable_2();
        wrong_construct_String_Throwable_3();
        wrong_construct_String_Throwable_4();
        wrong_construct_String_Throwable_5();
        wrong_construct_String_Throwable_6();
        wrong_construct_String_Throwable_7();
        wrong_construct_Throwable_1();
        wrong_construct_Throwable_2();
        wrong_construct_Throwable_3();
        wrong_construct_Throwable_4();
        wrong_construct_Throwable_5();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        GeneralSecurityException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException("m");
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        NoSuchAlgorithmException e1 = new NoSuchAlgorithmException((String) null);
        /*@ nullable */ String msg3 = e1.getMessage(); //@ check msg3 == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException("m", c);
        /*@ nullable */ String msg4 = e0.getMessage(); //@ check msg4.equals("m");
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        NoSuchAlgorithmException e1 = new NoSuchAlgorithmException((String) null, c);
        /*@ nullable */ String msg5 = e1.getMessage(); //@ check msg5 == null;
        //@ check e1.getCause() == c;
        NoSuchAlgorithmException e2 = new NoSuchAlgorithmException("m", (Throwable) null);
        /*@ nullable */ String msg6 = e2.getMessage(); //@ check msg6.equals("m");
        //@ check e2.getCause() == null;
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException(c);
        /*@ nullable */ String msg7 = e0.getMessage(); //@ check msg7 != null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        NoSuchAlgorithmException e1 = new NoSuchAlgorithmException((Throwable) null);
        /*@ nullable */ String msg8 = e1.getMessage(); //@ check msg8 == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_noargs_1() {
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException();
        /*@ nullable */ String msg9 = e0.getMessage();
        //@ check msg9 != null;
    }

    public static void wrong_construct_noargs_2() {
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_1() {
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException("m");
        /*@ nullable */ String msg10 = e0.getMessage();
        //@ check !msg10.equals("m");
    }

    public static void wrong_construct_String_2() {
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        NoSuchAlgorithmException e1 = new NoSuchAlgorithmException((String) null);
        /*@ nullable */ String msg11 = e1.getMessage();
        //@ check msg11 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        NoSuchAlgorithmException e1 = new NoSuchAlgorithmException((String) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_Throwable_1() {
        Throwable c = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException("m", c);
        /*@ nullable */ String msg12 = e0.getMessage();
        //@ check !msg12.equals("m");
    }

    public static void wrong_construct_String_Throwable_2() {
        Throwable c = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException("m", c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_String_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        NoSuchAlgorithmException e1 = new NoSuchAlgorithmException((String) null, c);
        /*@ nullable */ String msg13 = e1.getMessage();
        //@ check msg13 != null;
    }

    public static void wrong_construct_String_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        NoSuchAlgorithmException e1 = new NoSuchAlgorithmException((String) null, c);
        //@ check e1.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_6() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        NoSuchAlgorithmException e2 = new NoSuchAlgorithmException("m", (Throwable) null);
        /*@ nullable */ String msg14 = e2.getMessage();
        //@ check !msg14.equals("m");
    }

    public static void wrong_construct_String_Throwable_7() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        NoSuchAlgorithmException e2 = new NoSuchAlgorithmException("m", (Throwable) null);
        //@ check e2.getCause() != null;
    }

    public static void wrong_construct_Throwable_1() {
        Throwable c = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException(c);
        /*@ nullable */ String msg15 = e0.getMessage();
        //@ check msg15 == null;
    }

    public static void wrong_construct_Throwable_2() {
        Throwable c = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException(c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        NoSuchAlgorithmException e1 = new NoSuchAlgorithmException((Throwable) null);
        /*@ nullable */ String msg16 = e1.getMessage();
        //@ check msg16 != null;
    }

    public static void wrong_construct_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        NoSuchAlgorithmException e0 = new NoSuchAlgorithmException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        NoSuchAlgorithmException e1 = new NoSuchAlgorithmException((Throwable) null);
        //@ check e1.getCause() != null;
    }
}
