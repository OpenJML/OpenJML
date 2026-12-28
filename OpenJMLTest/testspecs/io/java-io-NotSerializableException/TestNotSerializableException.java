import java.io.*;

public class TestNotSerializableException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String();
        construct_noargs();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        wrong_construct_noargs_1();
        wrong_construct_noargs_2();
        wrong_construct_noargs_3();
        System.out.println("DONE");
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        NotSerializableException e0 = new NotSerializableException("m");
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        NotSerializableException e1 = new NotSerializableException((String) null);
        /*@ nullable */ String msg2 = e1.getMessage(); //@ check msg2 == null;
        //@ check e1.getCause() == null;
        ObjectStreamException s = e0;
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        NotSerializableException e0 = new NotSerializableException();
        /*@ nullable */ String msg3 = e0.getMessage(); //@ check msg3 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void wrong_construct_String_1() {
        NotSerializableException e0 = new NotSerializableException("m");
        /*@ nullable */ String msg4 = e0.getMessage();
        //@ check !msg4.equals("m");
    }

    public static void wrong_construct_String_2() {
        NotSerializableException e0 = new NotSerializableException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        NotSerializableException e0 = new NotSerializableException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        NotSerializableException e0 = new NotSerializableException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        NotSerializableException e1 = new NotSerializableException((String) null);
        /*@ nullable */ String msg5 = e1.getMessage();
        //@ check msg5 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        NotSerializableException e0 = new NotSerializableException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        NotSerializableException e1 = new NotSerializableException((String) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_noargs_1() {
        NotSerializableException e0 = new NotSerializableException();
        /*@ nullable */ String msg6 = e0.getMessage();
        //@ check msg6 != null;
    }

    public static void wrong_construct_noargs_2() {
        NotSerializableException e0 = new NotSerializableException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        NotSerializableException e0 = new NotSerializableException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }
}
