import java.nio.file.*;

public class TestFileSystemLoopException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        file();
        wrong_file_1();
        wrong_file_2();
        wrong_file_3();
        wrong_file_4();
        wrong_file_5();
        wrong_file_6();
        fileNull();
        wrong_fileNull_1();
        wrong_fileNull_2();
        superclass();
        wrong_superclass();
        System.out.println("DONE");
    }

    public static void file() {
        FileSystemLoopException e = new FileSystemLoopException("f");
        //@ check e.getFile() == "f";
        //@ check e.getOtherFile() == null;
        //@ check e.getReason() == null;
        //@ check e.getCause() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg.equals("f");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void fileNull() {
        FileSystemLoopException e = new FileSystemLoopException((String) null);
        //@ check e.getFile() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void superclass() {
        FileSystemException e = new FileSystemLoopException("f");
        //@ check e.getFile() == "f";
    }

    public static void wrong_file_1() {
        FileSystemLoopException e = new FileSystemLoopException("f");
        //@ check e.getFile() != "f";
    }

    public static void wrong_file_2() {
        FileSystemLoopException e = new FileSystemLoopException("f");
        //@ check e.getOtherFile() != null;
    }

    public static void wrong_file_3() {
        FileSystemLoopException e = new FileSystemLoopException("f");
        //@ check e.getReason() != null;
    }

    public static void wrong_file_4() {
        FileSystemLoopException e = new FileSystemLoopException("f");
        //@ check e.getCause() != null;
    }

    public static void wrong_file_5() {
        FileSystemLoopException e = new FileSystemLoopException("f");
        /*@ nullable */ String msg = e.getMessage();
        //@ check !(msg.equals("f"));
    }

    public static void wrong_file_6() {
        FileSystemLoopException e = new FileSystemLoopException("f");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_fileNull_1() {
        FileSystemLoopException e = new FileSystemLoopException((String) null);
        //@ check e.getFile() != null;
    }

    public static void wrong_fileNull_2() {
        FileSystemLoopException e = new FileSystemLoopException((String) null);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
    }

    public static void wrong_superclass() {
        FileSystemException e = new FileSystemLoopException("f");
        //@ check e.getFile() != "f";
    }
}
