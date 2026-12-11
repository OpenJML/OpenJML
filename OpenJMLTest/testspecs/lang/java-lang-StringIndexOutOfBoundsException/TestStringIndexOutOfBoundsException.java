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
        //@ check e0.getMessage() == null;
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
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        StringIndexOutOfBoundsException e1 = new StringIndexOutOfBoundsException((String) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        StringIndexOutOfBoundsException e0 = new StringIndexOutOfBoundsException();
        //@ check e0.getMessage() != null;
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
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        StringIndexOutOfBoundsException e1 = new StringIndexOutOfBoundsException((String) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }
}
