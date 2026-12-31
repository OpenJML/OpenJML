import java.io.*;

public class TestInvalidClassException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_all();
        wrong_construct_all_1();
        wrong_construct_all_2();
        wrong_construct_all_3();
        wrong_construct_all_4();
        wrong_construct_all_5();
        wrong_construct_all_6();
        wrong_construct_all_7();
        wrong_construct_all_8();
        wrong_construct_all_9();
        wrong_construct_all_10();
        wrong_construct_all_11();
        wrong_construct_all_12();
        classNameMessage();
        wrong_classNameMessage();
        className("C", "r");
        wrong_message(new InvalidClassException("r"));
        System.out.println("DONE");
    }

    public static void construct_all() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvalidClassException e0 = new InvalidClassException("r");
        //@ check e0.classname == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        InvalidClassException e1 = new InvalidClassException("C", "r");
        //@ check e1.classname == "C";
        //@ check e1.getCause() == null;
        InvalidClassException e2 = new InvalidClassException((String) null, (String) null);
        //@ check e2.classname == null;
        InvalidClassException e3 = new InvalidClassException("r", c);
        //@ check e3.classname == null;
        //@ check e3.getCause() == c;
        thrown = false;
        try { e3.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e3.getCause() == c;
        InvalidClassException e4 = new InvalidClassException("C", "r", c);
        //@ check e4.classname == "C";
        //@ check e4.getCause() == c;
        InvalidClassException e5 = new InvalidClassException("C", "r", null);
        //@ check e5.getCause() == null;
        ObjectStreamException s = e0;
    }

    public static void wrong_construct_all_1() {
        InvalidClassException e0 = new InvalidClassException("r");
        //@ check e0.classname != null;
    }

    public static void wrong_construct_all_2() {
        InvalidClassException e0 = new InvalidClassException("r");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_all_3() {
        Throwable c2 = new RuntimeException();
        InvalidClassException e0 = new InvalidClassException("r");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_all_4() {
        Throwable c2 = new RuntimeException();
        InvalidClassException e0 = new InvalidClassException("r");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidClassException e1 = new InvalidClassException("C", "r");
        //@ check e1.classname != "C";
    }

    public static void wrong_construct_all_5() {
        Throwable c2 = new RuntimeException();
        InvalidClassException e0 = new InvalidClassException("r");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidClassException e1 = new InvalidClassException("C", "r");
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_all_6() {
        Throwable c2 = new RuntimeException();
        InvalidClassException e0 = new InvalidClassException("r");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidClassException e2 = new InvalidClassException((String) null, (String) null);
        //@ check e2.classname != null;
    }

    public static void wrong_construct_all_7() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvalidClassException e0 = new InvalidClassException("r");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidClassException e3 = new InvalidClassException("r", c);
        //@ check e3.classname != null;
    }

    public static void wrong_construct_all_8() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvalidClassException e0 = new InvalidClassException("r");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidClassException e3 = new InvalidClassException("r", c);
        //@ check e3.getCause() != c;
    }

    public static void wrong_construct_all_9() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvalidClassException e0 = new InvalidClassException("r");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidClassException e3 = new InvalidClassException("r", c);
        thrown = false;
        try { e3.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e3.getCause() == c);
    }

    public static void wrong_construct_all_10() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvalidClassException e0 = new InvalidClassException("r");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidClassException e3 = new InvalidClassException("r", c);
        thrown = false;
        try { e3.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidClassException e4 = new InvalidClassException("C", "r", c);
        //@ check e4.classname != "C";
    }

    public static void wrong_construct_all_11() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvalidClassException e0 = new InvalidClassException("r");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidClassException e3 = new InvalidClassException("r", c);
        thrown = false;
        try { e3.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidClassException e4 = new InvalidClassException("C", "r", c);
        //@ check e4.getCause() != c;
    }

    public static void wrong_construct_all_12() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvalidClassException e0 = new InvalidClassException("r");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidClassException e3 = new InvalidClassException("r", c);
        thrown = false;
        try { e3.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidClassException e5 = new InvalidClassException("C", "r", null);
        //@ check e5.getCause() != null;
    }

    public static void classNameMessage() {
        InvalidClassException e0 = new InvalidClassException("A", "r");
        String msg = e0.getMessage();
        //@ check msg.equals("A; r");
    }

    public static void wrong_classNameMessage() {
        InvalidClassException e0 = new InvalidClassException("A", "r");
        String msg = e0.getMessage();
        //@ check !msg.equals("A; r");
    }

    public static void className(String c, String r) {
        InvalidClassException e = new InvalidClassException(c, r), f = new InvalidClassException(r);
        //@ check e.classname == c & f.classname == null;
        /*@ nullable */ String m = f.getMessage(), n = e.getMessage();
    }

    public static void wrong_message(InvalidClassException e) {
        /*@ nullable */ String m = e.getMessage();
        //@ check m == null;
    }
}
