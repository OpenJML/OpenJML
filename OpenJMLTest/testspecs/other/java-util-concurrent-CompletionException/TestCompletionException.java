import java.util.concurrent.*;

public class TestCompletionException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        sub_noargs();
        sub_String();
        construct_String_Throwable();
        construct_Throwable();
        wrong_sub_noargs();
        wrong_sub_String();
        wrong_construct_String_Throwable_1();
        wrong_construct_String_Throwable_2();
        wrong_construct_String_Throwable_3();
        wrong_construct_String_Throwable_4();
        wrong_construct_String_Throwable_5();
        wrong_construct_String_Throwable_6();
        wrong_construct_String_Throwable_7();
        wrong_construct_Throwable_1();
        wrong_construct_Throwable_2();
        wrong_construct_Throwable_3();
        wrong_construct_Throwable_4();
        wrong_construct_Throwable_5();
        System.out.println("DONE");
    }

    static class Sub extends CompletionException {
        Sub() {
            super();
            /*@ nullable */ String msg0 = this.getMessage();
            //@ check msg0 == null;
            //@ check this.getCause() == null;
        }

        Sub(/*@ nullable */ String message) {
            super(message);
            /*@ nullable */ String msg0 = this.getMessage();
            //@ check (message == null ? msg0 == null : message.equals(msg0));
            //@ check this.getCause() == null;
        }
    }

    static class WrongSub_1 extends CompletionException {
        WrongSub_1() {
            super();
            /*@ nullable */ String msg0 = this.getMessage();
            //@ check msg0 != null;
        }

        WrongSub_1(/*@ nullable */ String message) {
            super(message);
            /*@ nullable */ String msg0 = this.getMessage();
            //@ check !((message == null ? msg0 == null : message.equals(msg0)));
        }
    }

    static class WrongSub_2 extends CompletionException {
        WrongSub_2() {
            super();
            //@ check this.getCause() != null;
        }

        WrongSub_2(/*@ nullable */ String message) {
            super(message);
            //@ check this.getCause() != null;
        }
    }

    public static void sub_noargs() {
        new Sub();
    }

    public static void sub_String() {
        new Sub("m");
        new Sub((String) null);
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        CompletionException e0 = new CompletionException("m", c);
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0.equals("m");
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        CompletionException e1 = new CompletionException((String) null, c);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 == null;
        //@ check e1.getCause() == c;
        CompletionException e2 = new CompletionException("m", (Throwable) null);
        /*@ nullable */ String msg2 = e2.getMessage();
        //@ check msg2.equals("m");
        //@ check e2.getCause() == null;
        RuntimeException s = e0;
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        CompletionException e0 = new CompletionException(c);
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0 != null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        CompletionException e1 = new CompletionException((Throwable) null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_sub_noargs() {
        new WrongSub_1();
        new WrongSub_2();
    }

    public static void wrong_sub_String() {
        new WrongSub_1("m");
        new WrongSub_2("m");
        new WrongSub_1((String) null);
        new WrongSub_2((String) null);
    }

    public static void wrong_construct_String_Throwable_1() {
        Throwable c = new RuntimeException();
        CompletionException e0 = new CompletionException("m", c);
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check !(msg0.equals("m"));
    }

    public static void wrong_construct_String_Throwable_2() {
        Throwable c = new RuntimeException();
        CompletionException e0 = new CompletionException("m", c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        CompletionException e0 = new CompletionException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_String_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        CompletionException e0 = new CompletionException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        CompletionException e1 = new CompletionException((String) null, c);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 != null;
    }

    public static void wrong_construct_String_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        CompletionException e0 = new CompletionException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        CompletionException e1 = new CompletionException((String) null, c);
        //@ check e1.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_6() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        CompletionException e0 = new CompletionException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        CompletionException e2 = new CompletionException("m", (Throwable) null);
        /*@ nullable */ String msg2 = e2.getMessage();
        //@ check !(msg2.equals("m"));
    }

    public static void wrong_construct_String_Throwable_7() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        CompletionException e0 = new CompletionException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        CompletionException e2 = new CompletionException("m", (Throwable) null);
        //@ check e2.getCause() != null;
    }

    public static void wrong_construct_Throwable_1() {
        Throwable c = new RuntimeException();
        CompletionException e0 = new CompletionException(c);
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0 == null;
    }

    public static void wrong_construct_Throwable_2() {
        Throwable c = new RuntimeException();
        CompletionException e0 = new CompletionException(c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        CompletionException e0 = new CompletionException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        CompletionException e0 = new CompletionException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        CompletionException e1 = new CompletionException((Throwable) null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 != null;
    }

    public static void wrong_construct_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        CompletionException e0 = new CompletionException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        CompletionException e1 = new CompletionException((Throwable) null);
        //@ check e1.getCause() != null;
    }
}
