import java.nio.file.*;

public class TestFileAlreadyExistsException {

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

    public static void file() {
        FileAlreadyExistsException e = new FileAlreadyExistsException("f");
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
        FileAlreadyExistsException e = new FileAlreadyExistsException((String) null);
        //@ check e.getFile() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void files() {
        FileAlreadyExistsException e = new FileAlreadyExistsException("f", "g", "r");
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
        FileAlreadyExistsException e = new FileAlreadyExistsException(null, null, null);
        //@ check e.getFile() == null;
        //@ check e.getOtherFile() == null;
        //@ check e.getReason() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void reasonOnly() {
        FileAlreadyExistsException e = new FileAlreadyExistsException(null, null, "r");
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg.equals("r");
    }

    public static void superclass() {
        FileSystemException e = new FileAlreadyExistsException("f");
        //@ check e.getFile() == "f";
    }

    public static void wrong_file_1() {
        FileAlreadyExistsException e = new FileAlreadyExistsException("f");
        //@ check e.getFile() != "f";
    }

    public static void wrong_file_2() {
        FileAlreadyExistsException e = new FileAlreadyExistsException("f");
        //@ check e.getOtherFile() != null;
    }

    public static void wrong_file_3() {
        FileAlreadyExistsException e = new FileAlreadyExistsException("f");
        //@ check e.getReason() != null;
    }

    public static void wrong_file_4() {
        FileAlreadyExistsException e = new FileAlreadyExistsException("f");
        //@ check e.getCause() != null;
    }

    public static void wrong_file_5() {
        FileAlreadyExistsException e = new FileAlreadyExistsException("f");
        /*@ nullable */ String msg = e.getMessage();
        //@ check !(msg.equals("f"));
    }

    public static void wrong_file_6() {
        FileAlreadyExistsException e = new FileAlreadyExistsException("f");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_fileNull_1() {
        FileAlreadyExistsException e = new FileAlreadyExistsException((String) null);
        //@ check e.getFile() != null;
    }

    public static void wrong_fileNull_2() {
        FileAlreadyExistsException e = new FileAlreadyExistsException((String) null);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
    }

    public static void wrong_files_1() {
        FileAlreadyExistsException e = new FileAlreadyExistsException("f", "g", "r");
        //@ check e.getFile() != "f";
    }

    public static void wrong_files_2() {
        FileAlreadyExistsException e = new FileAlreadyExistsException("f", "g", "r");
        //@ check e.getOtherFile() != "g";
    }

    public static void wrong_files_3() {
        FileAlreadyExistsException e = new FileAlreadyExistsException("f", "g", "r");
        //@ check e.getReason() != "r";
    }

    public static void wrong_files_4() {
        FileAlreadyExistsException e = new FileAlreadyExistsException("f", "g", "r");
        //@ check e.getCause() != null;
    }

    public static void wrong_files_5() {
        FileAlreadyExistsException e = new FileAlreadyExistsException("f", "g", "r");
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void wrong_files_6() {
        FileAlreadyExistsException e = new FileAlreadyExistsException("f", "g", "r");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_filesNull_1() {
        FileAlreadyExistsException e = new FileAlreadyExistsException(null, null, null);
        //@ check e.getFile() != null;
    }

    public static void wrong_filesNull_2() {
        FileAlreadyExistsException e = new FileAlreadyExistsException(null, null, null);
        //@ check e.getOtherFile() != null;
    }

    public static void wrong_filesNull_3() {
        FileAlreadyExistsException e = new FileAlreadyExistsException(null, null, null);
        //@ check e.getReason() != null;
    }

    public static void wrong_filesNull_4() {
        FileAlreadyExistsException e = new FileAlreadyExistsException(null, null, null);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
    }

    public static void wrong_reasonOnly() {
        FileAlreadyExistsException e = new FileAlreadyExistsException(null, null, "r");
        /*@ nullable */ String msg = e.getMessage();
        //@ check !(msg.equals("r"));
    }

    public static void wrong_superclass() {
        FileSystemException e = new FileAlreadyExistsException("f");
        //@ check e.getFile() != "f";
    }
}
