import java.io.*;

public class TestObjectStreamException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        sub_String();
        sub_String_Throwable();
        sub_noargs();
        sub_Throwable();
        wrong_sub_String();
        wrong_sub_String_Throwable();
        wrong_sub_noargs();
        wrong_sub_Throwable();
        System.out.println("DONE");
    }

    static class Sub extends ObjectStreamException {
        Sub(/*@ nullable */ String message) {
            super(message);
            //@ check this.getMessage() == message;
            //@ check this.getCause() == null;
        }

        Sub(/*@ nullable */ String message, /*@ nullable */ Throwable cause) {
            super(message, cause);
            //@ check this.getMessage() == message;
            //@ check this.getCause() == cause;
        }

        Sub() {
            super();
            //@ check this.getMessage() == null;
            //@ check this.getCause() == null;
        }

        Sub(/*@ nullable */ Throwable cause) {
            super(cause);
            //@ check (this.getMessage() == null) == (cause == null);
            //@ check this.getCause() == cause;
        }
    }

    static class WrongSub extends ObjectStreamException {
        WrongSub(/*@ nullable */ String message) {
            super(message);
            //@ check this.getMessage() != message;
            //@ check this.getCause() != null;
        }

        WrongSub(/*@ nullable */ String message, /*@ nullable */ Throwable cause) {
            super(message, cause);
            //@ check this.getMessage() != message;
            //@ check this.getCause() != cause;
        }

        WrongSub() {
            super();
            //@ check this.getMessage() != null;
            //@ check this.getCause() != null;
        }

        WrongSub(/*@ nullable */ Throwable cause) {
            super(cause);
            //@ check !((this.getMessage() == null) == (cause == null));
            //@ check this.getCause() != cause;
        }
    }

    public static void sub_String() {
        new Sub("m");
        new Sub((String) null);
    }

    public static void sub_String_Throwable() {
        Throwable c = new RuntimeException();
        new Sub("m", c);
        new Sub((String) null, c);
        new Sub("m", (Throwable) null);
    }

    public static void sub_noargs() {
        new Sub();
    }

    public static void sub_Throwable() {
        Throwable c = new RuntimeException();
        new Sub(c);
        new Sub((Throwable) null);
    }

    public static void wrong_sub_String() {
        new WrongSub("m");
        new WrongSub((String) null);
    }

    public static void wrong_sub_String_Throwable() {
        Throwable c = new RuntimeException();
        new WrongSub("m", c);
        new WrongSub((String) null, c);
        new WrongSub("m", (Throwable) null);
    }

    public static void wrong_sub_noargs() {
        new WrongSub();
    }

    public static void wrong_sub_Throwable() {
        Throwable c = new RuntimeException();
        new WrongSub(c);
        new WrongSub((Throwable) null);
    }
}
