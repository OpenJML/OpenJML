public class TestBootstrapMethodError {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        construct_String_Throwable();
        construct_Throwable();
        wrong_construct_noargs();
        wrong_construct_String();
        wrong_construct_String_Throwable();
        wrong_construct_Throwable();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        BootstrapMethodError e0 = new BootstrapMethodError();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        LinkageError s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        BootstrapMethodError e0 = new BootstrapMethodError("m");
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        BootstrapMethodError e1 = new BootstrapMethodError((String) null);
        /*@ nullable */ String msg3 = e1.getMessage(); //@ check msg3 == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        BootstrapMethodError e0 = new BootstrapMethodError("m", c);
        /*@ nullable */ String msg4 = e0.getMessage(); //@ check msg4.equals("m");
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        BootstrapMethodError e1 = new BootstrapMethodError((String) null, c);
        /*@ nullable */ String msg5 = e1.getMessage(); //@ check msg5 == null;
        //@ check e1.getCause() == c;
        BootstrapMethodError e2 = new BootstrapMethodError("m", (Throwable) null);
        /*@ nullable */ String msg6 = e2.getMessage(); //@ check msg6.equals("m");
        //@ check e2.getCause() == null;
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        BootstrapMethodError e0 = new BootstrapMethodError(c);
        /*@ nullable */ String msg7 = e0.getMessage(); //@ check msg7 != null;
        //@ check e0.getCause() == c;
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        BootstrapMethodError e1 = new BootstrapMethodError((Throwable) null);
        /*@ nullable */ String msg8 = e1.getMessage(); //@ check msg8 == null;
        //@ check e1.getCause() == null;
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e1.getCause() == null;
    }

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        BootstrapMethodError e0 = new BootstrapMethodError();
        /*@ nullable */ String msg9 = e0.getMessage(); //@ check msg9 != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        LinkageError s = e0;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        BootstrapMethodError e0 = new BootstrapMethodError("m");
        /*@ nullable */ String msg10 = e0.getMessage(); //@ check !msg10.equals("m");
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        BootstrapMethodError e1 = new BootstrapMethodError((String) null);
        /*@ nullable */ String msg11 = e1.getMessage(); //@ check msg11 != null;
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        BootstrapMethodError e0 = new BootstrapMethodError("m", c);
        /*@ nullable */ String msg12 = e0.getMessage(); //@ check !msg12.equals("m");
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        BootstrapMethodError e1 = new BootstrapMethodError((String) null, c);
        /*@ nullable */ String msg13 = e1.getMessage(); //@ check msg13 != null;
        //@ check e1.getCause() != c;
        BootstrapMethodError e2 = new BootstrapMethodError("m", (Throwable) null);
        /*@ nullable */ String msg14 = e2.getMessage(); //@ check !msg14.equals("m");
        //@ check e2.getCause() != null;
    }

    public static void wrong_construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        BootstrapMethodError e0 = new BootstrapMethodError(c);
        /*@ nullable */ String msg15 = e0.getMessage(); //@ check msg15 == null;
        //@ check e0.getCause() != c;
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        BootstrapMethodError e1 = new BootstrapMethodError((Throwable) null);
        /*@ nullable */ String msg16 = e1.getMessage(); //@ check msg16 != null;
        //@ check e1.getCause() != null;
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e1.getCause() == null);
    }
}
