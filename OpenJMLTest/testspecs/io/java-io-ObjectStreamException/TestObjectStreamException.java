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

    static class WrongSub_1 extends ObjectStreamException {
        WrongSub_1(/*@ nullable */ String message) {
            super(message);
            /*@ nullable */ String msg5 = this.getMessage();
            //@ check !(message == null ? msg5 == null : message.equals(msg5));
        }

        WrongSub_1(/*@ nullable */ String message, /*@ nullable */ Throwable cause) {
            super(message, cause);
            /*@ nullable */ String msg6 = this.getMessage();
            //@ check !(message == null ? msg6 == null : message.equals(msg6));
        }

        WrongSub_1() {
            super();
            /*@ nullable */ String msg7 = this.getMessage();
            //@ check msg7 != null;
        }

        WrongSub_1(/*@ nullable */ Throwable cause) {
            super(cause);
            /*@ nullable */ String msg8 = this.getMessage();
            //@ check !((msg8 == null) == (cause == null));
        }
    }

    static class WrongSub_2 extends ObjectStreamException {
        WrongSub_2(/*@ nullable */ String message) {
            super(message);
            //@ check this.getCause() != null;
        }

        WrongSub_2(/*@ nullable */ String message, /*@ nullable */ Throwable cause) {
            super(message, cause);
            //@ check this.getCause() != cause;
        }

        WrongSub_2() {
            super();
            //@ check this.getCause() != null;
        }

        WrongSub_2(/*@ nullable */ Throwable cause) {
            super(cause);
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
        new WrongSub_1("m");
        new WrongSub_2("m");
        new WrongSub_1((String) null);
        new WrongSub_2((String) null);
    }

    public static void wrong_sub_String_Throwable() {
        Throwable c = new RuntimeException();
        new WrongSub_1("m", c);
        new WrongSub_2("m", c);
        new WrongSub_1((String) null, c);
        new WrongSub_2((String) null, c);
        new WrongSub_1("m", (Throwable) null);
        new WrongSub_2("m", (Throwable) null);
    }

    public static void wrong_sub_noargs() {
        new WrongSub_1();
        new WrongSub_2();
    }

    public static void wrong_sub_Throwable() {
        Throwable c = new RuntimeException();
        new WrongSub_1(c);
        new WrongSub_2(c);
        new WrongSub_1((Throwable) null);
        new WrongSub_2((Throwable) null);
    }
}
