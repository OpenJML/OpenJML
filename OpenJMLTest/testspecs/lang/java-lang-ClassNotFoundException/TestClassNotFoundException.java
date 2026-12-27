public class TestClassNotFoundException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        construct_String_Throwable();
        getException();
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
        wrong_getException_1();
        wrong_getException_2();
        wrong_getException_3();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == null;
        ReflectiveOperationException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException("m");
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == null;
        ClassNotFoundException e1 = new ClassNotFoundException((String) null);
        /*@ nullable */ String msg3 = e1.getMessage(); //@ check msg3 == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException("m", c);
        /*@ nullable */ String msg4 = e0.getMessage(); //@ check msg4.equals("m");
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        ClassNotFoundException e1 = new ClassNotFoundException((String) null, c);
        /*@ nullable */ String msg5 = e1.getMessage(); //@ check msg5 == null;
        //@ check e1.getCause() == c;
        ClassNotFoundException e2 = new ClassNotFoundException("m", (Throwable) null);
        /*@ nullable */ String msg6 = e2.getMessage(); //@ check msg6.equals("m");
        //@ check e2.getCause() == null;
    }

    public static void getException() {
        Throwable c = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException("m", c);
        //@ check e0.getException() == c;
        ClassNotFoundException e1 = new ClassNotFoundException("m");
        //@ check e1.getException() == null;
        ClassNotFoundException e2 = new ClassNotFoundException();
        //@ check e2.getException() == null;
    }

    public static void wrong_construct_noargs_1() {
        ClassNotFoundException e0 = new ClassNotFoundException();
        /*@ nullable */ String msg7 = e0.getMessage();
        //@ check msg7 != null;
    }

    public static void wrong_construct_noargs_2() {
        ClassNotFoundException e0 = new ClassNotFoundException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == null);
    }

    public static void wrong_construct_String_1() {
        ClassNotFoundException e0 = new ClassNotFoundException("m");
        /*@ nullable */ String msg8 = e0.getMessage();
        //@ check !msg8.equals("m");
    }

    public static void wrong_construct_String_2() {
        ClassNotFoundException e0 = new ClassNotFoundException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == null);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ClassNotFoundException e1 = new ClassNotFoundException((String) null);
        /*@ nullable */ String msg9 = e1.getMessage();
        //@ check msg9 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ClassNotFoundException e1 = new ClassNotFoundException((String) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_Throwable_1() {
        Throwable c = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException("m", c);
        /*@ nullable */ String msg10 = e0.getMessage();
        //@ check !msg10.equals("m");
    }

    public static void wrong_construct_String_Throwable_2() {
        Throwable c = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException("m", c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_String_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ClassNotFoundException e1 = new ClassNotFoundException((String) null, c);
        /*@ nullable */ String msg11 = e1.getMessage();
        //@ check msg11 != null;
    }

    public static void wrong_construct_String_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ClassNotFoundException e1 = new ClassNotFoundException((String) null, c);
        //@ check e1.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_6() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ClassNotFoundException e2 = new ClassNotFoundException("m", (Throwable) null);
        /*@ nullable */ String msg12 = e2.getMessage();
        //@ check !msg12.equals("m");
    }

    public static void wrong_construct_String_Throwable_7() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ClassNotFoundException e2 = new ClassNotFoundException("m", (Throwable) null);
        //@ check e2.getCause() != null;
    }

    public static void wrong_getException_1() {
        Throwable c = new RuntimeException();
        ClassNotFoundException e0 = new ClassNotFoundException("m", c);
        //@ check e0.getException() != c;
    }

    public static void wrong_getException_2() {
        ClassNotFoundException e1 = new ClassNotFoundException("m");
        //@ check e1.getException() != null;
    }

    public static void wrong_getException_3() {
        ClassNotFoundException e2 = new ClassNotFoundException();
        //@ check e2.getException() != null;
    }
}
