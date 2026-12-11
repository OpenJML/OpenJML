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
            //@ check this.getMessage() == null;
            //@ check this.getCause() == null;
        }

        Sub(/*@ nullable */ String message) {
            super(message);
            //@ check this.getMessage() == message;
            //@ check this.getCause() == null;
        }
    }

    static class WrongSub extends ExecutionException {
        WrongSub() {
            super();
            //@ check this.getMessage() != null;
            //@ check this.getCause() != null;
        }

        WrongSub(/*@ nullable */ String message) {
            super(message);
            //@ check this.getMessage() != message;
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
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        ExecutionException e1 = new ExecutionException((String) null, c);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == c;
        ExecutionException e2 = new ExecutionException("m", (Throwable) null);
        //@ check e2.getMessage() == "m";
        //@ check e2.getCause() == null;
        Exception s = e0;
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ExecutionException e0 = new ExecutionException(c);
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        ExecutionException e1 = new ExecutionException((Throwable) null);
        //@ check e1.getMessage() == null;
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
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        ExecutionException e1 = new ExecutionException((String) null, c);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != c;
        ExecutionException e2 = new ExecutionException("m", (Throwable) null);
        //@ check e2.getMessage() != "m";
        //@ check e2.getCause() != null;
        Exception s = e0;
    }

    public static void wrong_construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ExecutionException e0 = new ExecutionException(c);
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        ExecutionException e1 = new ExecutionException((Throwable) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }
}
