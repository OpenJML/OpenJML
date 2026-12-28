public class TestRuntimeException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        construct_String_Throwable();
        construct_Throwable();
        sub_String_Throwable_boolean_boolean();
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
        wrong_sub_String_Throwable_boolean_boolean();
        System.out.println("DONE");
    }

    static class Sub extends RuntimeException {
        Sub(/*@ nullable */ String message, /*@ nullable */ Throwable cause, boolean enableSuppression, boolean writableStackTrace) {
            super(message, cause, enableSuppression, writableStackTrace);
            /*@ nullable */ String msg1 = this.getMessage(); //@ check message == null ? msg1 == null : message.equals(msg1);
            //@ check this.getCause() == cause;
        }
    }

    static class WrongSub_1 extends RuntimeException {
        WrongSub_1(/*@ nullable */ String message, /*@ nullable */ Throwable cause, boolean enableSuppression, boolean writableStackTrace) {
            super(message, cause, enableSuppression, writableStackTrace);
            /*@ nullable */ String msg2 = this.getMessage();
            //@ check !(message == null ? msg2 == null : message.equals(msg2));
        }
    }

    static class WrongSub_2 extends RuntimeException {
        WrongSub_2(/*@ nullable */ String message, /*@ nullable */ Throwable cause, boolean enableSuppression, boolean writableStackTrace) {
            super(message, cause, enableSuppression, writableStackTrace);
            //@ check this.getCause() != cause;
        }
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException();
        /*@ nullable */ String msg3 = e0.getMessage(); //@ check msg3 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        Exception s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m");
        /*@ nullable */ String msg4 = e0.getMessage(); //@ check msg4.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        RuntimeException e1 = new RuntimeException((String) null);
        /*@ nullable */ String msg5 = e1.getMessage(); //@ check msg5 == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m", c);
        /*@ nullable */ String msg6 = e0.getMessage(); //@ check msg6.equals("m");
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        RuntimeException e1 = new RuntimeException((String) null, c);
        /*@ nullable */ String msg7 = e1.getMessage(); //@ check msg7 == null;
        //@ check e1.getCause() == c;
        RuntimeException e2 = new RuntimeException("m", (Throwable) null);
        /*@ nullable */ String msg8 = e2.getMessage(); //@ check msg8.equals("m");
        //@ check e2.getCause() == null;
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException(c);
        /*@ nullable */ String msg9 = e0.getMessage(); //@ check msg9 != null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        RuntimeException e1 = new RuntimeException((Throwable) null);
        /*@ nullable */ String msg10 = e1.getMessage(); //@ check msg10 == null;
        //@ check e1.getCause() == null;
    }

    public static void sub_String_Throwable_boolean_boolean() {
        Throwable c = new RuntimeException();
        new Sub("m", c, true, true);
        new Sub((String) null, c, true, true);
        new Sub("m", (Throwable) null, true, true);
    }

    public static void wrong_construct_noargs_1() {
        RuntimeException e0 = new RuntimeException();
        /*@ nullable */ String msg11 = e0.getMessage();
        //@ check msg11 != null;
    }

    public static void wrong_construct_noargs_2() {
        RuntimeException e0 = new RuntimeException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_1() {
        RuntimeException e0 = new RuntimeException("m");
        /*@ nullable */ String msg12 = e0.getMessage();
        //@ check !msg12.equals("m");
    }

    public static void wrong_construct_String_2() {
        RuntimeException e0 = new RuntimeException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RuntimeException e1 = new RuntimeException((String) null);
        /*@ nullable */ String msg13 = e1.getMessage();
        //@ check msg13 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RuntimeException e1 = new RuntimeException((String) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_Throwable_1() {
        Throwable c = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m", c);
        /*@ nullable */ String msg14 = e0.getMessage();
        //@ check !msg14.equals("m");
    }

    public static void wrong_construct_String_Throwable_2() {
        Throwable c = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m", c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_String_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RuntimeException e1 = new RuntimeException((String) null, c);
        /*@ nullable */ String msg15 = e1.getMessage();
        //@ check msg15 != null;
    }

    public static void wrong_construct_String_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RuntimeException e1 = new RuntimeException((String) null, c);
        //@ check e1.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_6() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RuntimeException e2 = new RuntimeException("m", (Throwable) null);
        /*@ nullable */ String msg16 = e2.getMessage();
        //@ check !msg16.equals("m");
    }

    public static void wrong_construct_String_Throwable_7() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RuntimeException e2 = new RuntimeException("m", (Throwable) null);
        //@ check e2.getCause() != null;
    }

    public static void wrong_construct_Throwable_1() {
        Throwable c = new RuntimeException();
        RuntimeException e0 = new RuntimeException(c);
        /*@ nullable */ String msg17 = e0.getMessage();
        //@ check msg17 == null;
    }

    public static void wrong_construct_Throwable_2() {
        Throwable c = new RuntimeException();
        RuntimeException e0 = new RuntimeException(c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RuntimeException e1 = new RuntimeException((Throwable) null);
        /*@ nullable */ String msg18 = e1.getMessage();
        //@ check msg18 != null;
    }

    public static void wrong_construct_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RuntimeException e1 = new RuntimeException((Throwable) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_sub_String_Throwable_boolean_boolean() {
        Throwable c = new RuntimeException();
        new WrongSub_1("m", c, true, true);
        new WrongSub_2("m", c, true, true);
        new WrongSub_1((String) null, c, true, true);
        new WrongSub_2((String) null, c, true, true);
        new WrongSub_1("m", (Throwable) null, true, true);
        new WrongSub_2("m", (Throwable) null, true, true);
    }
}
