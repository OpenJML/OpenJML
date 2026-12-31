import java.nio.file.attribute.*;
import java.nio.file.*;

public class TestPosixFileAttributes {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        query(Files.readAttributes(Path.of("."), PosixFileAttributes.class));
        wrong_query_1(Files.readAttributes(Path.of("."), PosixFileAttributes.class));
        wrong_query_2(Files.readAttributes(Path.of("."), PosixFileAttributes.class));
        wrong_query_3(Files.readAttributes(Path.of("."), PosixFileAttributes.class));
        wrong_query_4(Files.readAttributes(Path.of("."), PosixFileAttributes.class));
        System.out.println("DONE");
    }

    public static void query(PosixFileAttributes f) throws java.io.IOException {
        UserPrincipal o = f.owner();
        //@ check o == f.owner();
        GroupPrincipal g = f.group();
        //@ check g == f.group();
        java.util.Set<PosixFilePermission> p = f.permissions();
        //@ check p != null;
        //@ check f.size() >= 0;
    }

    public static void wrong_query_1(PosixFileAttributes f) throws java.io.IOException {
        UserPrincipal o = f.owner();
        //@ check o != f.owner();
    }

    public static void wrong_query_2(PosixFileAttributes f) throws java.io.IOException {
        UserPrincipal o = f.owner();
        GroupPrincipal g = f.group();
        //@ check g != f.group();
    }

    public static void wrong_query_3(PosixFileAttributes f) throws java.io.IOException {
        UserPrincipal o = f.owner();
        GroupPrincipal g = f.group();
        java.util.Set<PosixFilePermission> p = f.permissions();
        //@ check p == null;
    }

    public static void wrong_query_4(PosixFileAttributes f) throws java.io.IOException {
        UserPrincipal o = f.owner();
        GroupPrincipal g = f.group();
        java.util.Set<PosixFilePermission> p = f.permissions();
        //@ check !(f.size() >= 0);
    }
}
