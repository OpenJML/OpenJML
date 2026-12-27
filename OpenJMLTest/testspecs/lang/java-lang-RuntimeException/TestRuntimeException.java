public class TestRuntimeException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        construct_String_Throwable();
        construct_Throwable();
        sub_String_Throwable_boolean_boolean();
        wrong_construct_noargs();
        wrong_construct_String();
        wrong_construct_String_Throwable();
        wrong_construct_Throwable();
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

    static class WrongSub extends RuntimeException {
        WrongSub(/*@ nullable */ String message, /*@ nullable */ Throwable cause, boolean enableSuppression, boolean writableStackTrace) {
            super(message, cause, enableSuppression, writableStackTrace);
            /*@ nullable */ String msg2 = this.getMessage(); //@ check !(message == null ? msg2 == null : message.equals(msg2));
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

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException();
        /*@ nullable */ String msg11 = e0.getMessage(); //@ check msg11 != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        Exception s = e0;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m");
        /*@ nullable */ String msg12 = e0.getMessage(); //@ check !msg12.equals("m");
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        RuntimeException e1 = new RuntimeException((String) null);
        /*@ nullable */ String msg13 = e1.getMessage(); //@ check msg13 != null;
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m", c);
        /*@ nullable */ String msg14 = e0.getMessage(); //@ check !msg14.equals("m");
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        RuntimeException e1 = new RuntimeException((String) null, c);
        /*@ nullable */ String msg15 = e1.getMessage(); //@ check msg15 != null;
        //@ check e1.getCause() != c;
        RuntimeException e2 = new RuntimeException("m", (Throwable) null);
        /*@ nullable */ String msg16 = e2.getMessage(); //@ check !msg16.equals("m");
        //@ check e2.getCause() != null;
    }

    public static void wrong_construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException(c);
        /*@ nullable */ String msg17 = e0.getMessage(); //@ check msg17 == null;
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        RuntimeException e1 = new RuntimeException((Throwable) null);
        /*@ nullable */ String msg18 = e1.getMessage(); //@ check msg18 != null;
        //@ check e1.getCause() != null;
    }

    public static void wrong_sub_String_Throwable_boolean_boolean() {
        Throwable c = new RuntimeException();
        new WrongSub("m", c, true, true);
        new WrongSub((String) null, c, true, true);
        new WrongSub("m", (Throwable) null, true, true);
    }
}
