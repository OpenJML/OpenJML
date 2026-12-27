public class TestTypeNotPresentException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_Throwable();
        wrong_construct_String_Throwable_1();
        wrong_construct_String_Throwable_2();
        wrong_construct_String_Throwable_3();
        wrong_construct_String_Throwable_4();
        wrong_construct_String_Throwable_5();
        wrong_construct_String_Throwable_6();
        wrong_construct_String_Throwable_7();
        wrong_construct_String_Throwable_8();
        System.out.println("DONE");
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        TypeNotPresentException e0 = new TypeNotPresentException("T", c);
        //@ check e0.typeName() == "T";
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 != null;
        //@ check e0.getCause() == c;
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        TypeNotPresentException e1 = new TypeNotPresentException(null, null);
        //@ check e1.typeName() == null;
        /*@ nullable */ String msg2 = e1.getMessage(); //@ check msg2 != null;
        //@ check e1.getCause() == null;
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e1.getCause() == null;
    }

    public static void wrong_construct_String_Throwable_1() {
        Throwable c = new RuntimeException();
        TypeNotPresentException e0 = new TypeNotPresentException("T", c);
        //@ check e0.typeName() != "T";
    }

    public static void wrong_construct_String_Throwable_2() {
        Throwable c = new RuntimeException();
        TypeNotPresentException e0 = new TypeNotPresentException("T", c);
        /*@ nullable */ String msg3 = e0.getMessage();
        //@ check msg3 == null;
    }

    public static void wrong_construct_String_Throwable_3() {
        Throwable c = new RuntimeException();
        TypeNotPresentException e0 = new TypeNotPresentException("T", c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        TypeNotPresentException e0 = new TypeNotPresentException("T", c);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_String_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        TypeNotPresentException e0 = new TypeNotPresentException("T", c);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        TypeNotPresentException e1 = new TypeNotPresentException(null, null);
        //@ check e1.typeName() != null;
    }

    public static void wrong_construct_String_Throwable_6() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        TypeNotPresentException e0 = new TypeNotPresentException("T", c);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        TypeNotPresentException e1 = new TypeNotPresentException(null, null);
        /*@ nullable */ String msg4 = e1.getMessage();
        //@ check msg4 == null;
    }

    public static void wrong_construct_String_Throwable_7() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        TypeNotPresentException e0 = new TypeNotPresentException("T", c);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        TypeNotPresentException e1 = new TypeNotPresentException(null, null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_Throwable_8() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        TypeNotPresentException e0 = new TypeNotPresentException("T", c);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        TypeNotPresentException e1 = new TypeNotPresentException(null, null);
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e1.getCause() == null);
    }
}
