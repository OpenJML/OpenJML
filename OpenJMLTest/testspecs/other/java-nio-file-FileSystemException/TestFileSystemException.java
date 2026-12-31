import java.nio.file.*;

public class TestFileSystemException {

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
        System.out.println("DONE");
    }

    public static void file() {
        FileSystemException e = new FileSystemException("f");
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
        FileSystemException e = new FileSystemException((String) null);
        //@ check e.getFile() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void files() {
        FileSystemException e = new FileSystemException("f", "g", "r");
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
        FileSystemException e = new FileSystemException(null, null, null);
        //@ check e.getFile() == null;
        //@ check e.getOtherFile() == null;
        //@ check e.getReason() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void reasonOnly() {
        FileSystemException e = new FileSystemException(null, null, "r");
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg.equals("r");
    }

    public static void wrong_file_1() {
        FileSystemException e = new FileSystemException("f");
        //@ check e.getFile() != "f";
    }

    public static void wrong_file_2() {
        FileSystemException e = new FileSystemException("f");
        //@ check e.getOtherFile() != null;
    }

    public static void wrong_file_3() {
        FileSystemException e = new FileSystemException("f");
        //@ check e.getReason() != null;
    }

    public static void wrong_file_4() {
        FileSystemException e = new FileSystemException("f");
        //@ check e.getCause() != null;
    }

    public static void wrong_file_5() {
        FileSystemException e = new FileSystemException("f");
        /*@ nullable */ String msg = e.getMessage();
        //@ check !(msg.equals("f"));
    }

    public static void wrong_file_6() {
        FileSystemException e = new FileSystemException("f");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_fileNull_1() {
        FileSystemException e = new FileSystemException((String) null);
        //@ check e.getFile() != null;
    }

    public static void wrong_fileNull_2() {
        FileSystemException e = new FileSystemException((String) null);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
    }

    public static void wrong_files_1() {
        FileSystemException e = new FileSystemException("f", "g", "r");
        //@ check e.getFile() != "f";
    }

    public static void wrong_files_2() {
        FileSystemException e = new FileSystemException("f", "g", "r");
        //@ check e.getOtherFile() != "g";
    }

    public static void wrong_files_3() {
        FileSystemException e = new FileSystemException("f", "g", "r");
        //@ check e.getReason() != "r";
    }

    public static void wrong_files_4() {
        FileSystemException e = new FileSystemException("f", "g", "r");
        //@ check e.getCause() != null;
    }

    public static void wrong_files_5() {
        FileSystemException e = new FileSystemException("f", "g", "r");
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void wrong_files_6() {
        FileSystemException e = new FileSystemException("f", "g", "r");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_filesNull_1() {
        FileSystemException e = new FileSystemException(null, null, null);
        //@ check e.getFile() != null;
    }

    public static void wrong_filesNull_2() {
        FileSystemException e = new FileSystemException(null, null, null);
        //@ check e.getOtherFile() != null;
    }

    public static void wrong_filesNull_3() {
        FileSystemException e = new FileSystemException(null, null, null);
        //@ check e.getReason() != null;
    }

    public static void wrong_filesNull_4() {
        FileSystemException e = new FileSystemException(null, null, null);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
    }

    public static void wrong_reasonOnly() {
        FileSystemException e = new FileSystemException(null, null, "r");
        /*@ nullable */ String msg = e.getMessage();
        //@ check !(msg.equals("r"));
    }
}
