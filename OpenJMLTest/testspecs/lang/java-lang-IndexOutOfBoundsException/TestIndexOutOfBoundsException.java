public class TestIndexOutOfBoundsException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        construct_int();
        construct_long();
        wrong_construct_noargs();
        wrong_construct_String();
        wrong_construct_int();
        wrong_construct_long();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException();
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        java.lang.RuntimeException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException("m");
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        IndexOutOfBoundsException e1 = new IndexOutOfBoundsException((String) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_int() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException(5);
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_long() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException(5L);
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException();
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        java.lang.RuntimeException s = e0;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException("m");
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        IndexOutOfBoundsException e1 = new IndexOutOfBoundsException((String) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_int() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException(5);
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_long() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException(5L);
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }
}
