import java.nio.file.attribute.*;

public class TestDosFileAttributes {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(new Attrs());
        wrong_query_1(new Attrs());
        wrong_query_2(new Attrs());
        wrong_query_3(new Attrs());
        wrong_query_4(new Attrs());
        System.out.println("DONE");
    }

    static class Attrs implements DosFileAttributes {
        public Attrs() { }
        public boolean isReadOnly() { return true; }
        public boolean isHidden() { return false; }
        public boolean isArchive() { return false; }
        public boolean isSystem() { return false; }
        public boolean isRegularFile() { return false; }
        public boolean isDirectory() { return false; }
        public boolean isSymbolicLink() { return false; }
        public boolean isOther() { return true; }
        public long size() { return 0; }
        public FileTime lastModifiedTime() { return FileTime.fromMillis(0); }
        public FileTime lastAccessTime() { return FileTime.fromMillis(0); }
        public FileTime creationTime() { return FileTime.fromMillis(0); }
        public /*@ nullable */ Object fileKey() { return null; }
    }

    public static void query(DosFileAttributes f) {
        boolean r = f.isReadOnly(), h = f.isHidden(), a = f.isArchive(), s = f.isSystem();
        //@ check r == f.isReadOnly();
        //@ check h == f.isHidden();
        //@ check a == f.isArchive();
        //@ check s == f.isSystem();
    }

    public static void wrong_query_1(DosFileAttributes f) {
        boolean r = f.isReadOnly(), h = f.isHidden(), a = f.isArchive(), s = f.isSystem();
        //@ check r != f.isReadOnly();
    }

    public static void wrong_query_2(DosFileAttributes f) {
        boolean r = f.isReadOnly(), h = f.isHidden(), a = f.isArchive(), s = f.isSystem();
        //@ check h != f.isHidden();
    }

    public static void wrong_query_3(DosFileAttributes f) {
        boolean r = f.isReadOnly(), h = f.isHidden(), a = f.isArchive(), s = f.isSystem();
        //@ check a != f.isArchive();
    }

    public static void wrong_query_4(DosFileAttributes f) {
        boolean r = f.isReadOnly(), h = f.isHidden(), a = f.isArchive(), s = f.isSystem();
        //@ check s != f.isSystem();
    }
}
