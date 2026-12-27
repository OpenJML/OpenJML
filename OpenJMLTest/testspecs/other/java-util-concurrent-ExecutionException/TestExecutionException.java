import java.util.concurrent.*;

public class TestExecutionException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        sub_noargs();
        sub_String();
        construct_String_Throwable();
        construct_Throwable();
        wrong_sub_noargs();
        wrong_sub_String();
        wrong_construct_String_Throwable();
        wrong_construct_Throwable();
        System.out.println("DONE");
    }

    static class Sub extends ExecutionException {
        Sub() {
            super();
            /*@ nullable */ String msg1 = this.getMessage(); //@ check msg1 == null;
            //@ check this.getCause() == null;
        }

        Sub(/*@ nullable */ String message) {
            super(message);
            /*@ nullable */ String msg2 = this.getMessage(); //@ check message == null ? msg2 == null : message.equals(msg2);
            //@ check this.getCause() == null;
        }
    }

    static class WrongSub extends ExecutionException {
        WrongSub() {
            super();
            /*@ nullable */ String msg3 = this.getMessage(); //@ check msg3 != null;
            //@ check this.getCause() != null;
        }

        WrongSub(/*@ nullable */ String message) {
            super(message);
            /*@ nullable */ String msg4 = this.getMessage(); //@ check !(message == null ? msg4 == null : message.equals(msg4));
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
        ExecutionException e0 = new ExecutionException("m", c);
        /*@ nullable */ String msg5 = e0.getMessage(); //@ check msg5.equals("m");
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        ExecutionException e1 = new ExecutionException((String) null, c);
        /*@ nullable */ String msg6 = e1.getMessage(); //@ check msg6 == null;
        //@ check e1.getCause() == c;
        ExecutionException e2 = new ExecutionException("m", (Throwable) null);
        /*@ nullable */ String msg7 = e2.getMessage(); //@ check msg7.equals("m");
        //@ check e2.getCause() == null;
        Exception s = e0;
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ExecutionException e0 = new ExecutionException(c);
        /*@ nullable */ String msg8 = e0.getMessage(); //@ check msg8 != null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        ExecutionException e1 = new ExecutionException((Throwable) null);
        /*@ nullable */ String msg9 = e1.getMessage(); //@ check msg9 == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_sub_noargs() {
        new WrongSub();
    }

    public static void wrong_sub_String() {
        new WrongSub("m");
        new WrongSub((String) null);
    }

    public static void wrong_construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ExecutionException e0 = new ExecutionException("m", c);
        /*@ nullable */ String msg10 = e0.getMessage(); //@ check !msg10.equals("m");
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        ExecutionException e1 = new ExecutionException((String) null, c);
        /*@ nullable */ String msg11 = e1.getMessage(); //@ check msg11 != null;
        //@ check e1.getCause() != c;
        ExecutionException e2 = new ExecutionException("m", (Throwable) null);
        /*@ nullable */ String msg12 = e2.getMessage(); //@ check !msg12.equals("m");
        //@ check e2.getCause() != null;
        Exception s = e0;
    }

    public static void wrong_construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ExecutionException e0 = new ExecutionException(c);
        /*@ nullable */ String msg13 = e0.getMessage(); //@ check msg13 == null;
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        ExecutionException e1 = new ExecutionException((Throwable) null);
        /*@ nullable */ String msg14 = e1.getMessage(); //@ check msg14 != null;
        //@ check e1.getCause() != null;
    }
}
