public class TestReflectiveOperationException {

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
        ReflectiveOperationException e0 = new ReflectiveOperationException();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        Exception s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException("m");
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        ReflectiveOperationException e1 = new ReflectiveOperationException((String) null);
        /*@ nullable */ String msg3 = e1.getMessage(); //@ check msg3 == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException("m", c);
        /*@ nullable */ String msg4 = e0.getMessage(); //@ check msg4.equals("m");
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        ReflectiveOperationException e1 = new ReflectiveOperationException((String) null, c);
        /*@ nullable */ String msg5 = e1.getMessage(); //@ check msg5 == null;
        //@ check e1.getCause() == c;
        ReflectiveOperationException e2 = new ReflectiveOperationException("m", (Throwable) null);
        /*@ nullable */ String msg6 = e2.getMessage(); //@ check msg6.equals("m");
        //@ check e2.getCause() == null;
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException(c);
        /*@ nullable */ String msg7 = e0.getMessage(); //@ check msg7 != null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        ReflectiveOperationException e1 = new ReflectiveOperationException((Throwable) null);
        /*@ nullable */ String msg8 = e1.getMessage(); //@ check msg8 == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_noargs_1() {
        ReflectiveOperationException e0 = new ReflectiveOperationException();
        /*@ nullable */ String msg9 = e0.getMessage();
        //@ check msg9 != null;
    }

    public static void wrong_construct_noargs_2() {
        ReflectiveOperationException e0 = new ReflectiveOperationException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_1() {
        ReflectiveOperationException e0 = new ReflectiveOperationException("m");
        /*@ nullable */ String msg10 = e0.getMessage();
        //@ check !msg10.equals("m");
    }

    public static void wrong_construct_String_2() {
        ReflectiveOperationException e0 = new ReflectiveOperationException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ReflectiveOperationException e1 = new ReflectiveOperationException((String) null);
        /*@ nullable */ String msg11 = e1.getMessage();
        //@ check msg11 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ReflectiveOperationException e1 = new ReflectiveOperationException((String) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_Throwable_1() {
        Throwable c = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException("m", c);
        /*@ nullable */ String msg12 = e0.getMessage();
        //@ check !msg12.equals("m");
    }

    public static void wrong_construct_String_Throwable_2() {
        Throwable c = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException("m", c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_String_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ReflectiveOperationException e1 = new ReflectiveOperationException((String) null, c);
        /*@ nullable */ String msg13 = e1.getMessage();
        //@ check msg13 != null;
    }

    public static void wrong_construct_String_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ReflectiveOperationException e1 = new ReflectiveOperationException((String) null, c);
        //@ check e1.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_6() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ReflectiveOperationException e2 = new ReflectiveOperationException("m", (Throwable) null);
        /*@ nullable */ String msg14 = e2.getMessage();
        //@ check !msg14.equals("m");
    }

    public static void wrong_construct_String_Throwable_7() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ReflectiveOperationException e2 = new ReflectiveOperationException("m", (Throwable) null);
        //@ check e2.getCause() != null;
    }

    public static void wrong_construct_Throwable_1() {
        Throwable c = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException(c);
        /*@ nullable */ String msg15 = e0.getMessage();
        //@ check msg15 == null;
    }

    public static void wrong_construct_Throwable_2() {
        Throwable c = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException(c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ReflectiveOperationException e1 = new ReflectiveOperationException((Throwable) null);
        /*@ nullable */ String msg16 = e1.getMessage();
        //@ check msg16 != null;
    }

    public static void wrong_construct_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ReflectiveOperationException e0 = new ReflectiveOperationException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ReflectiveOperationException e1 = new ReflectiveOperationException((Throwable) null);
        //@ check e1.getCause() != null;
    }
}
