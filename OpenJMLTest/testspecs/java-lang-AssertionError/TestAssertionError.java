public class TestAssertionError {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_boolean();
        construct_char();
        construct_int();
        construct_long();
        construct_float();
        construct_double();
        construct_String_Throwable();
        construct_Object();
        wrong_construct_noargs();
        wrong_construct_boolean();
        wrong_construct_char();
        wrong_construct_int();
        wrong_construct_long();
        wrong_construct_float();
        wrong_construct_double();
        wrong_construct_String_Throwable();
        wrong_construct_Object();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError();
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        java.lang.Error s = e0;
    }

    public static void construct_boolean() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(true);
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_char() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError('x');
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_int() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(5);
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_long() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(5L);
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_float() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(1.5f);
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_double() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(1.5);
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError("m", c);
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        AssertionError e1 = new AssertionError((String) null, c);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == c;
        AssertionError e2 = new AssertionError("m", (Throwable) null);
        //@ check e2.getMessage() == "m";
        //@ check e2.getCause() == null;
    }

    public static void construct_Object() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError((Object) "m");
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        AssertionError e1 = new AssertionError((Object) c);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() == c;
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e1.getCause() == c;
        AssertionError e2 = new AssertionError(new Object());
        //@ check e2.getMessage() != null;
        //@ check e2.getCause() == null;
        AssertionError e3 = new AssertionError((Object) null);
        //@ check e3.getMessage() != null;
        //@ check e3.getCause() == null;
    }

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError();
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        java.lang.Error s = e0;
    }

    public static void wrong_construct_boolean() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(true);
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_char() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError('x');
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_int() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(5);
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_long() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(5L);
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_float() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(1.5f);
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_double() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(1.5);
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError("m", c);
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        AssertionError e1 = new AssertionError((String) null, c);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != c;
        AssertionError e2 = new AssertionError("m", (Throwable) null);
        //@ check e2.getMessage() != "m";
        //@ check e2.getCause() != null;
    }

    public static void wrong_construct_Object() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError((Object) "m");
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        AssertionError e1 = new AssertionError((Object) c);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() != c;
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e1.getCause() == c);
        AssertionError e2 = new AssertionError(new Object());
        //@ check e2.getMessage() == null;
        //@ check e2.getCause() != null;
        AssertionError e3 = new AssertionError((Object) null);
        //@ check e3.getMessage() == null;
        //@ check e3.getCause() != null;
    }
}
