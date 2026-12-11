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
            //@ check this.getMessage() == message;
            //@ check this.getCause() == cause;
        }
    }

    static class WrongSub extends RuntimeException {
        WrongSub(/*@ nullable */ String message, /*@ nullable */ Throwable cause, boolean enableSuppression, boolean writableStackTrace) {
            super(message, cause, enableSuppression, writableStackTrace);
            //@ check this.getMessage() != message;
            //@ check this.getCause() != cause;
        }
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException();
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        Exception s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m");
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        RuntimeException e1 = new RuntimeException((String) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m", c);
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        RuntimeException e1 = new RuntimeException((String) null, c);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == c;
        RuntimeException e2 = new RuntimeException("m", (Throwable) null);
        //@ check e2.getMessage() == "m";
        //@ check e2.getCause() == null;
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException(c);
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        RuntimeException e1 = new RuntimeException((Throwable) null);
        //@ check e1.getMessage() == null;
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
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        Exception s = e0;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m");
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        RuntimeException e1 = new RuntimeException((String) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException("m", c);
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        RuntimeException e1 = new RuntimeException((String) null, c);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != c;
        RuntimeException e2 = new RuntimeException("m", (Throwable) null);
        //@ check e2.getMessage() != "m";
        //@ check e2.getCause() != null;
    }

    public static void wrong_construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RuntimeException e0 = new RuntimeException(c);
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        RuntimeException e1 = new RuntimeException((Throwable) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }

    public static void wrong_sub_String_Throwable_boolean_boolean() {
        Throwable c = new RuntimeException();
        new WrongSub("m", c, true, true);
        new WrongSub((String) null, c, true, true);
        new WrongSub("m", (Throwable) null, true, true);
    }
}
