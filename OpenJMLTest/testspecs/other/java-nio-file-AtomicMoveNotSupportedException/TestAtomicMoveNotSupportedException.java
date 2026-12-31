import java.nio.file.*;

public class TestAtomicMoveNotSupportedException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        files();
        wrong_files_1();
        wrong_files_2();
        wrong_files_3();
        wrong_files_4();
        wrong_files_5();
        wrong_files_6();
        filesNull();
        wrong_filesNull_1();
        wrong_filesNull_2();
        wrong_filesNull_3();
        wrong_filesNull_4();
        reasonOnly();
        wrong_reasonOnly();
        superclass();
        wrong_superclass();
        System.out.println("DONE");
    }

    public static void files() {
        AtomicMoveNotSupportedException e = new AtomicMoveNotSupportedException("f", "g", "r");
        //@ check e.getFile() == "f";
        //@ check e.getOtherFile() == "g";
        //@ check e.getReason() == "r";
        //@ check e.getCause() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void filesNull() {
        AtomicMoveNotSupportedException e = new AtomicMoveNotSupportedException(null, null, null);
        //@ check e.getFile() == null;
        //@ check e.getOtherFile() == null;
        //@ check e.getReason() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void reasonOnly() {
        AtomicMoveNotSupportedException e = new AtomicMoveNotSupportedException(null, null, "r");
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg.equals("r");
    }

    public static void superclass() {
        FileSystemException e = new AtomicMoveNotSupportedException("f", "g", "r");
        //@ check e.getFile() == "f";
    }

    public static void wrong_files_1() {
        AtomicMoveNotSupportedException e = new AtomicMoveNotSupportedException("f", "g", "r");
        //@ check e.getFile() != "f";
    }

    public static void wrong_files_2() {
        AtomicMoveNotSupportedException e = new AtomicMoveNotSupportedException("f", "g", "r");
        //@ check e.getOtherFile() != "g";
    }

    public static void wrong_files_3() {
        AtomicMoveNotSupportedException e = new AtomicMoveNotSupportedException("f", "g", "r");
        //@ check e.getReason() != "r";
    }

    public static void wrong_files_4() {
        AtomicMoveNotSupportedException e = new AtomicMoveNotSupportedException("f", "g", "r");
        //@ check e.getCause() != null;
    }

    public static void wrong_files_5() {
        AtomicMoveNotSupportedException e = new AtomicMoveNotSupportedException("f", "g", "r");
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void wrong_files_6() {
        AtomicMoveNotSupportedException e = new AtomicMoveNotSupportedException("f", "g", "r");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_filesNull_1() {
        AtomicMoveNotSupportedException e = new AtomicMoveNotSupportedException(null, null, null);
        //@ check e.getFile() != null;
    }

    public static void wrong_filesNull_2() {
        AtomicMoveNotSupportedException e = new AtomicMoveNotSupportedException(null, null, null);
        //@ check e.getOtherFile() != null;
    }

    public static void wrong_filesNull_3() {
        AtomicMoveNotSupportedException e = new AtomicMoveNotSupportedException(null, null, null);
        //@ check e.getReason() != null;
    }

    public static void wrong_filesNull_4() {
        AtomicMoveNotSupportedException e = new AtomicMoveNotSupportedException(null, null, null);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
    }

    public static void wrong_reasonOnly() {
        AtomicMoveNotSupportedException e = new AtomicMoveNotSupportedException(null, null, "r");
        /*@ nullable */ String msg = e.getMessage();
        //@ check !(msg.equals("r"));
    }

    public static void wrong_superclass() {
        FileSystemException e = new AtomicMoveNotSupportedException("f", "g", "r");
        //@ check e.getFile() != "f";
    }
}
