import java.io.*;

public class TestInvalidClassException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_all();
        wrong_construct_all();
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

    public static void wrong_construct_all() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvalidClassException e0 = new InvalidClassException("r");
        //@ check e0.classname != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        InvalidClassException e1 = new InvalidClassException("C", "r");
        //@ check e1.classname != "C";
        //@ check e1.getCause() != null;
        InvalidClassException e2 = new InvalidClassException((String) null, (String) null);
        //@ check e2.classname != null;
        InvalidClassException e3 = new InvalidClassException("r", c);
        //@ check e3.classname != null;
        //@ check e3.getCause() != c;
        thrown = false;
        try { e3.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e3.getCause() == c);
        InvalidClassException e4 = new InvalidClassException("C", "r", c);
        //@ check e4.classname != "C";
        //@ check e4.getCause() != c;
        InvalidClassException e5 = new InvalidClassException("C", "r", null);
        //@ check e5.getCause() != null;
        ObjectStreamException s = e0;
    }
}
