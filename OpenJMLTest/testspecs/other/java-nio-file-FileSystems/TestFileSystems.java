import java.nio.file.*;
import java.net.URI;

public class TestFileSystems {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        getDefault();
        wrong_getDefault();
        byUri(URI.create("file:///"));
        wrong_byUri(URI.create("file:///"));
        newSystem(Path.of("nosuchfile"));
        wrong_newSystem(Path.of("nosuchfile"));
        System.out.println("DONE");
    }

    public static void getDefault() throws java.io.IOException {
        FileSystem f = FileSystems.getDefault();
        //@ check f == FileSystems.getDefault();
    }

    public static void byUri(URI u) throws java.io.IOException {
        FileSystem f = FileSystems.getFileSystem(u);
        //@ check f != null;
    }

    public static void newSystem(Path p) throws java.io.IOException {
        boolean failed = false;
        try { FileSystem f = FileSystems.newFileSystem(p); failed = f == null; } catch (java.io.IOException | ProviderNotFoundException e) { }
        //@ check !failed;
    }

    public static void wrong_getDefault() throws java.io.IOException {
        FileSystem f = FileSystems.getDefault();
        //@ check f != FileSystems.getDefault();
    }

    public static void wrong_byUri(URI u) throws java.io.IOException {
        FileSystem f = FileSystems.getFileSystem(u);
        //@ check f == null;
    }

    public static void wrong_newSystem(Path p) throws java.io.IOException {
        boolean failed = false;
        try { FileSystem f = FileSystems.newFileSystem(p); failed = f == null; } catch (java.io.IOException | ProviderNotFoundException e) { }
        //@ check failed;
    }
}
