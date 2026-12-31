import java.nio.file.attribute.*;
import java.nio.file.*;

public class TestBasicFileAttributes {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        query(Files.readAttributes(Path.of("."), BasicFileAttributes.class));
        wrong_query_1(Files.readAttributes(Path.of("."), BasicFileAttributes.class));
        wrong_query_2(Files.readAttributes(Path.of("."), BasicFileAttributes.class));
        wrong_query_3(Files.readAttributes(Path.of("."), BasicFileAttributes.class));
        wrong_query_4(Files.readAttributes(Path.of("."), BasicFileAttributes.class));
        wrong_query_5(Files.readAttributes(Path.of("."), BasicFileAttributes.class));
        wrong_query_6(Files.readAttributes(Path.of("."), BasicFileAttributes.class));
        System.out.println("DONE");
    }

    public static void query(BasicFileAttributes f) throws java.io.IOException {
        long n = f.size();
        //@ check n >= 0;
        //@ check f.isRegularFile() ==> !f.isDirectory();
        FileTime t = f.lastModifiedTime();
        //@ check t != null;
        FileTime u = f.lastAccessTime(), v = f.creationTime();
        //@ check u != null & v != null;
        boolean s = f.isSymbolicLink(), o = f.isOther();
        //@ check s == f.isSymbolicLink();
        //@ check f.isRegularFile() ==> !o;
        /*@ nullable */ Object k = f.fileKey();
    }

    public static void wrong_query_1(BasicFileAttributes f) throws java.io.IOException {
        long n = f.size();
        //@ check !(n >= 0);
    }

    public static void wrong_query_2(BasicFileAttributes f) throws java.io.IOException {
        long n = f.size();
        //@ check !(f.isRegularFile() ==> !f.isDirectory());
    }

    public static void wrong_query_3(BasicFileAttributes f) throws java.io.IOException {
        long n = f.size();
        FileTime t = f.lastModifiedTime();
        //@ check t == null;
    }

    public static void wrong_query_4(BasicFileAttributes f) throws java.io.IOException {
        long n = f.size();
        FileTime t = f.lastModifiedTime();
        FileTime u = f.lastAccessTime(), v = f.creationTime();
        //@ check !(u != null & v != null);
    }

    public static void wrong_query_5(BasicFileAttributes f) throws java.io.IOException {
        long n = f.size();
        FileTime t = f.lastModifiedTime();
        FileTime u = f.lastAccessTime(), v = f.creationTime();
        boolean s = f.isSymbolicLink(), o = f.isOther();
        //@ check s != f.isSymbolicLink();
    }

    public static void wrong_query_6(BasicFileAttributes f) throws java.io.IOException {
        long n = f.size();
        FileTime t = f.lastModifiedTime();
        FileTime u = f.lastAccessTime(), v = f.creationTime();
        boolean s = f.isSymbolicLink(), o = f.isOther();
        //@ check !(f.isRegularFile() ==> !o);
    }
}
