import java.lang.reflect.*;

public class TestInvocationTargetException {

    static class Sub extends InvocationTargetException {
        Sub() {
            super();
            //@ check this.getTargetException() == null;
            //@ check this.getCause() == null;
            /*@ nullable */ String msg1 = this.getMessage(); //@ check msg1 == null;
        }
    }

    static class WrongSub_1 extends InvocationTargetException {
        WrongSub_1() {
            super();
            //@ check this.getTargetException() != null;
        }
    }

    static class WrongSub_2 extends InvocationTargetException {
        WrongSub_2() {
            super();
            //@ check this.getCause() != null;
        }
    }

    static class WrongSub_3 extends InvocationTargetException {
        WrongSub_3() {
            super();
            /*@ nullable */ String msg2 = this.getMessage();
            //@ check msg2 != null;
        }
    }

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Throwable();
        sub_noargs();
        wrong_construct_Throwable_1();
        wrong_construct_Throwable_2();
        wrong_construct_Throwable_3();
        wrong_construct_Throwable_4();
        wrong_construct_Throwable_5();
        wrong_construct_Throwable_6();
        wrong_construct_Throwable_7();
        wrong_construct_Throwable_8();
        wrong_construct_Throwable_9();
        wrong_construct_Throwable_10();
        wrong_construct_Throwable_11();
        wrong_sub_noargs();
        System.out.println("DONE");
    }

    public static void construct_Throwable() {
        Throwable t = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvocationTargetException e0 = new InvocationTargetException(t);
        //@ check e0.getTargetException() == t;
        //@ check e0.getCause() == t;
        /*@ nullable */ String msg3 = e0.getMessage(); //@ check msg3 == null;
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == t;
        InvocationTargetException e1 = new InvocationTargetException(t, "m");
        //@ check e1.getTargetException() == t;
        //@ check e1.getCause() == t;
        /*@ nullable */ String msg4 = e1.getMessage(); //@ check msg4.equals("m");
        InvocationTargetException e2 = new InvocationTargetException(null, null);
        //@ check e2.getTargetException() == null;
        //@ check e2.getCause() == null;
        /*@ nullable */ String msg5 = e2.getMessage(); //@ check msg5 == null;
        InvocationTargetException e3 = new InvocationTargetException((Throwable) null);
        //@ check e3.getTargetException() == null;
        ReflectiveOperationException s = e0;
    }

    public static void sub_noargs() {
        new Sub();
    }

    public static void wrong_construct_Throwable_1() {
        Throwable t = new RuntimeException();
        InvocationTargetException e0 = new InvocationTargetException(t);
        //@ check e0.getTargetException() != t;
    }

    public static void wrong_construct_Throwable_2() {
        Throwable t = new RuntimeException();
        InvocationTargetException e0 = new InvocationTargetException(t);
        //@ check e0.getCause() != t;
    }

    public static void wrong_construct_Throwable_3() {
        Throwable t = new RuntimeException();
        InvocationTargetException e0 = new InvocationTargetException(t);
        /*@ nullable */ String msg6 = e0.getMessage();
        //@ check msg6 != null;
    }

    public static void wrong_construct_Throwable_4() {
        Throwable t = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvocationTargetException e0 = new InvocationTargetException(t);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == t);
    }

    public static void wrong_construct_Throwable_5() {
        Throwable t = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvocationTargetException e0 = new InvocationTargetException(t);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvocationTargetException e1 = new InvocationTargetException(t, "m");
        //@ check e1.getTargetException() != t;
    }

    public static void wrong_construct_Throwable_6() {
        Throwable t = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvocationTargetException e0 = new InvocationTargetException(t);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvocationTargetException e1 = new InvocationTargetException(t, "m");
        //@ check e1.getCause() != t;
    }

    public static void wrong_construct_Throwable_7() {
        Throwable t = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvocationTargetException e0 = new InvocationTargetException(t);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvocationTargetException e1 = new InvocationTargetException(t, "m");
        /*@ nullable */ String msg7 = e1.getMessage();
        //@ check !msg7.equals("m");
    }

    public static void wrong_construct_Throwable_8() {
        Throwable t = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvocationTargetException e0 = new InvocationTargetException(t);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvocationTargetException e2 = new InvocationTargetException(null, null);
        //@ check e2.getTargetException() != null;
    }

    public static void wrong_construct_Throwable_9() {
        Throwable t = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvocationTargetException e0 = new InvocationTargetException(t);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvocationTargetException e2 = new InvocationTargetException(null, null);
        //@ check e2.getCause() != null;
    }

    public static void wrong_construct_Throwable_10() {
        Throwable t = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvocationTargetException e0 = new InvocationTargetException(t);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvocationTargetException e2 = new InvocationTargetException(null, null);
        /*@ nullable */ String msg8 = e2.getMessage();
        //@ check msg8 != null;
    }

    public static void wrong_construct_Throwable_11() {
        Throwable t = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvocationTargetException e0 = new InvocationTargetException(t);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvocationTargetException e3 = new InvocationTargetException((Throwable) null);
        //@ check e3.getTargetException() != null;
    }

    public static void wrong_sub_noargs() {
        new WrongSub_1();
        new WrongSub_2();
        new WrongSub_3();
    }
}
