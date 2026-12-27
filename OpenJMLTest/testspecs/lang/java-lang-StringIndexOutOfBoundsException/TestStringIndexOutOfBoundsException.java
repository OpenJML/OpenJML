public class TestStringIndexOutOfBoundsException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_int();
        construct_String();
        wrong_construct_noargs();
        wrong_construct_int();
        wrong_construct_String();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        StringIndexOutOfBoundsException e0 = new StringIndexOutOfBoundsException();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        IndexOutOfBoundsException s = e0;
    }

    public static void construct_int() {
        Throwable c2 = new RuntimeException();
        StringIndexOutOfBoundsException e0 = new StringIndexOutOfBoundsException(5);
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        StringIndexOutOfBoundsException e0 = new StringIndexOutOfBoundsException("m");
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        StringIndexOutOfBoundsException e1 = new StringIndexOutOfBoundsException((String) null);
        /*@ nullable */ String msg3 = e1.getMessage(); //@ check msg3 == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        StringIndexOutOfBoundsException e0 = new StringIndexOutOfBoundsException();
        /*@ nullable */ String msg4 = e0.getMessage(); //@ check msg4 != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        IndexOutOfBoundsException s = e0;
    }

    public static void wrong_construct_int() {
        Throwable c2 = new RuntimeException();
        StringIndexOutOfBoundsException e0 = new StringIndexOutOfBoundsException(5);
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        StringIndexOutOfBoundsException e0 = new StringIndexOutOfBoundsException("m");
        /*@ nullable */ String msg5 = e0.getMessage(); //@ check !msg5.equals("m");
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        StringIndexOutOfBoundsException e1 = new StringIndexOutOfBoundsException((String) null);
        /*@ nullable */ String msg6 = e1.getMessage(); //@ check msg6 != null;
        //@ check e1.getCause() != null;
    }
}
