public class TestIndexOutOfBoundsException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        construct_int();
        construct_long();
        wrong_construct_noargs_1();
        wrong_construct_noargs_2();
        wrong_construct_noargs_3();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        wrong_construct_int_1();
        wrong_construct_int_2();
        wrong_construct_long_1();
        wrong_construct_long_2();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        java.lang.RuntimeException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException("m");
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        IndexOutOfBoundsException e1 = new IndexOutOfBoundsException((String) null);
        /*@ nullable */ String msg3 = e1.getMessage(); //@ check msg3 == null;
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

    public static void wrong_construct_noargs_1() {
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException();
        /*@ nullable */ String msg4 = e0.getMessage();
        //@ check msg4 != null;
    }

    public static void wrong_construct_noargs_2() {
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_1() {
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException("m");
        /*@ nullable */ String msg5 = e0.getMessage();
        //@ check !msg5.equals("m");
    }

    public static void wrong_construct_String_2() {
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        IndexOutOfBoundsException e1 = new IndexOutOfBoundsException((String) null);
        /*@ nullable */ String msg6 = e1.getMessage();
        //@ check msg6 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        IndexOutOfBoundsException e1 = new IndexOutOfBoundsException((String) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_int_1() {
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException(5);
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_int_2() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException(5);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_long_1() {
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException(5L);
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_long_2() {
        Throwable c2 = new RuntimeException();
        IndexOutOfBoundsException e0 = new IndexOutOfBoundsException(5L);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }
}
