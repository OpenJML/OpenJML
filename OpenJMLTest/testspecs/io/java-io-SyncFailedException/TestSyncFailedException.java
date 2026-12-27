import java.io.*;

public class TestSyncFailedException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        System.out.println("DONE");
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        SyncFailedException e0 = new SyncFailedException("m");
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        SyncFailedException e1 = new SyncFailedException((String) null);
        /*@ nullable */ String msg2 = e1.getMessage(); //@ check msg2 == null;
        //@ check e1.getCause() == null;
        IOException s = e0;
    }

    public static void wrong_construct_String_1() {
        SyncFailedException e0 = new SyncFailedException("m");
        /*@ nullable */ String msg3 = e0.getMessage();
        //@ check !msg3.equals("m");
    }

    public static void wrong_construct_String_2() {
        SyncFailedException e0 = new SyncFailedException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        SyncFailedException e0 = new SyncFailedException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        SyncFailedException e0 = new SyncFailedException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        SyncFailedException e1 = new SyncFailedException((String) null);
        /*@ nullable */ String msg4 = e1.getMessage();
        //@ check msg4 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        SyncFailedException e0 = new SyncFailedException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        SyncFailedException e1 = new SyncFailedException((String) null);
        //@ check e1.getCause() != null;
    }
}
