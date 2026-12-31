import java.nio.file.*;

public class TestFileSystemAlreadyExistsException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        wrong_construct_noargs_1();
        wrong_construct_noargs_2();
        wrong_construct_noargs_3();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        FileSystemAlreadyExistsException e0 = new FileSystemAlreadyExistsException();
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        RuntimeException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        FileSystemAlreadyExistsException e0 = new FileSystemAlreadyExistsException("m");
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        FileSystemAlreadyExistsException e1 = new FileSystemAlreadyExistsException((String) null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_noargs_1() {
        FileSystemAlreadyExistsException e0 = new FileSystemAlreadyExistsException();
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0 != null;
    }

    public static void wrong_construct_noargs_2() {
        FileSystemAlreadyExistsException e0 = new FileSystemAlreadyExistsException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        FileSystemAlreadyExistsException e0 = new FileSystemAlreadyExistsException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_1() {
        FileSystemAlreadyExistsException e0 = new FileSystemAlreadyExistsException("m");
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check !(msg0.equals("m"));
    }

    public static void wrong_construct_String_2() {
        FileSystemAlreadyExistsException e0 = new FileSystemAlreadyExistsException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        FileSystemAlreadyExistsException e0 = new FileSystemAlreadyExistsException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        FileSystemAlreadyExistsException e0 = new FileSystemAlreadyExistsException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        FileSystemAlreadyExistsException e1 = new FileSystemAlreadyExistsException((String) null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        FileSystemAlreadyExistsException e0 = new FileSystemAlreadyExistsException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        FileSystemAlreadyExistsException e1 = new FileSystemAlreadyExistsException((String) null);
        //@ check e1.getCause() != null;
    }
}
