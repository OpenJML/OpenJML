public class TestArrayIndexOutOfBoundsException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_int();
        construct_String();
        wrong_construct_noargs_1();
        wrong_construct_noargs_2();
        wrong_construct_noargs_3();
        wrong_construct_int_1();
        wrong_construct_int_2();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        ArrayIndexOutOfBoundsException e0 = new ArrayIndexOutOfBoundsException();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        IndexOutOfBoundsException s = e0;
    }

    public static void construct_int() {
        Throwable c2 = new RuntimeException();
        ArrayIndexOutOfBoundsException e0 = new ArrayIndexOutOfBoundsException(5);
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        ArrayIndexOutOfBoundsException e0 = new ArrayIndexOutOfBoundsException("m");
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        ArrayIndexOutOfBoundsException e1 = new ArrayIndexOutOfBoundsException((String) null);
        /*@ nullable */ String msg3 = e1.getMessage(); //@ check msg3 == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_noargs_1() {
        ArrayIndexOutOfBoundsException e0 = new ArrayIndexOutOfBoundsException();
        /*@ nullable */ String msg4 = e0.getMessage();
        //@ check msg4 != null;
    }

    public static void wrong_construct_noargs_2() {
        ArrayIndexOutOfBoundsException e0 = new ArrayIndexOutOfBoundsException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        ArrayIndexOutOfBoundsException e0 = new ArrayIndexOutOfBoundsException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_int_1() {
        ArrayIndexOutOfBoundsException e0 = new ArrayIndexOutOfBoundsException(5);
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_int_2() {
        Throwable c2 = new RuntimeException();
        ArrayIndexOutOfBoundsException e0 = new ArrayIndexOutOfBoundsException(5);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_1() {
        ArrayIndexOutOfBoundsException e0 = new ArrayIndexOutOfBoundsException("m");
        /*@ nullable */ String msg5 = e0.getMessage();
        //@ check !msg5.equals("m");
    }

    public static void wrong_construct_String_2() {
        ArrayIndexOutOfBoundsException e0 = new ArrayIndexOutOfBoundsException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        ArrayIndexOutOfBoundsException e0 = new ArrayIndexOutOfBoundsException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        ArrayIndexOutOfBoundsException e0 = new ArrayIndexOutOfBoundsException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ArrayIndexOutOfBoundsException e1 = new ArrayIndexOutOfBoundsException((String) null);
        /*@ nullable */ String msg6 = e1.getMessage();
        //@ check msg6 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        ArrayIndexOutOfBoundsException e0 = new ArrayIndexOutOfBoundsException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ArrayIndexOutOfBoundsException e1 = new ArrayIndexOutOfBoundsException((String) null);
        //@ check e1.getCause() != null;
    }
}
