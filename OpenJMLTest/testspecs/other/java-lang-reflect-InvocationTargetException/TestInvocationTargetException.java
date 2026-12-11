import java.lang.reflect.*;

public class TestInvocationTargetException {

    static class Sub extends InvocationTargetException {
        Sub() {
            super();
            //@ check this.getTargetException() == null;
            //@ check this.getCause() == null;
            //@ check this.getMessage() == null;
        }
    }

    static class WrongSub extends InvocationTargetException {
        WrongSub() {
            super();
            //@ check this.getTargetException() != null;
            //@ check this.getCause() != null;
            //@ check this.getMessage() != null;
        }
    }

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Throwable();
        sub_noargs();
        wrong_construct_Throwable();
        wrong_sub_noargs();
        System.out.println("DONE");
    }

    public static void construct_Throwable() {
        Throwable t = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvocationTargetException e0 = new InvocationTargetException(t);
        //@ check e0.getTargetException() == t;
        //@ check e0.getCause() == t;
        //@ check e0.getMessage() == null;
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == t;
        InvocationTargetException e1 = new InvocationTargetException(t, "m");
        //@ check e1.getTargetException() == t;
        //@ check e1.getCause() == t;
        //@ check e1.getMessage() == "m";
        InvocationTargetException e2 = new InvocationTargetException(null, null);
        //@ check e2.getTargetException() == null;
        //@ check e2.getCause() == null;
        //@ check e2.getMessage() == null;
        InvocationTargetException e3 = new InvocationTargetException((Throwable) null);
        //@ check e3.getTargetException() == null;
        ReflectiveOperationException s = e0;
    }

    public static void sub_noargs() {
        new Sub();
    }

    public static void wrong_construct_Throwable() {
        Throwable t = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvocationTargetException e0 = new InvocationTargetException(t);
        //@ check e0.getTargetException() != t;
        //@ check e0.getCause() != t;
        //@ check e0.getMessage() != null;
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == t);
        InvocationTargetException e1 = new InvocationTargetException(t, "m");
        //@ check e1.getTargetException() != t;
        //@ check e1.getCause() != t;
        //@ check e1.getMessage() != "m";
        InvocationTargetException e2 = new InvocationTargetException(null, null);
        //@ check e2.getTargetException() != null;
        //@ check e2.getCause() != null;
        //@ check e2.getMessage() != null;
        InvocationTargetException e3 = new InvocationTargetException((Throwable) null);
        //@ check e3.getTargetException() != null;
        ReflectiveOperationException s = e0;
    }

    public static void wrong_sub_noargs() {
        new WrongSub();
    }
}
