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
            /*@ nullable */ String msg1 = this.getMessage(); //@ check message == null ? msg1 == null : message.equals(msg1);
            //@ check this.getCause() == null;
        }

        Sub(/*@ nullable */ String message, /*@ nullable */ Throwable cause) {
            super(message, cause);
            /*@ nullable */ String msg2 = this.getMessage(); //@ check message == null ? msg2 == null : message.equals(msg2);
            //@ check this.getCause() == cause;
        }

        Sub() {
            super();
            /*@ nullable */ String msg3 = this.getMessage(); //@ check msg3 == null;
            //@ check this.getCause() == null;
        }

        Sub(/*@ nullable */ Throwable cause) {
            super(cause);
            /*@ nullable */ String msg4 = this.getMessage(); //@ check (msg4 == null) == (cause == null);
            //@ check this.getCause() == cause;
        }
    }

    static class WrongSub extends ObjectStreamException {
        WrongSub(/*@ nullable */ String message) {
            super(message);
            /*@ nullable */ String msg5 = this.getMessage(); //@ check !(message == null ? msg5 == null : message.equals(msg5));
            //@ check this.getCause() != null;
        }

        WrongSub(/*@ nullable */ String message, /*@ nullable */ Throwable cause) {
            super(message, cause);
            /*@ nullable */ String msg6 = this.getMessage(); //@ check !(message == null ? msg6 == null : message.equals(msg6));
            //@ check this.getCause() != cause;
        }

        WrongSub() {
            super();
            /*@ nullable */ String msg7 = this.getMessage(); //@ check msg7 != null;
            //@ check this.getCause() != null;
        }

        WrongSub(/*@ nullable */ Throwable cause) {
            super(cause);
            /*@ nullable */ String msg8 = this.getMessage(); //@ check !((msg8 == null) == (cause == null));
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
