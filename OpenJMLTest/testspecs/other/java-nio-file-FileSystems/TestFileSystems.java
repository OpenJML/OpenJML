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
        zipFiles(zip(), java.util.Map.of());
        wrong_zipFiles_1(zip(), java.util.Map.of());
        wrong_zipFiles_2(zip(), java.util.Map.of());
        zipUris(URI.create("jar:" + zip().toUri()), java.util.Map.of());
        wrong_zipUris(URI.create("jar:" + zip().toUri()), java.util.Map.of());
        System.out.println("DONE");
    }

    // A new zip file
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static Path zip() throws java.io.IOException {
        java.io.File f = java.io.File.createTempFile("test", ".zip");
        f.deleteOnExit();
        try (java.util.zip.ZipOutputStream z = new java.util.zip.ZipOutputStream(new java.io.FileOutputStream(f))) { z.putNextEntry(new java.util.zip.ZipEntry("a")); }
        return f.toPath();
    }

    // A new zip file
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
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

    public static void zipFiles(Path p, java.util.Map<String,?> m) throws java.io.IOException {
        FileSystem a = FileSystems.newFileSystem(p, (/*@ nullable */ ClassLoader)null), b = FileSystems.newFileSystem(p, m);
        //@ check a != b;
        FileSystem c = FileSystems.newFileSystem(p, m, null);
        //@ check c != b;
        a.close();
        b.close();
        c.close();
    }

    public static void zipUris(URI u, java.util.Map<String,?> m) throws java.io.IOException {
        FileSystem a = FileSystems.newFileSystem(u, m);
        a.close();
        FileSystem b = FileSystems.newFileSystem(u, m, null);
        //@ check a != b;
        b.close();
    }

    public static void wrong_zipFiles_1(Path p, java.util.Map<String,?> m) throws java.io.IOException {
        FileSystem a = FileSystems.newFileSystem(p, (/*@ nullable */ ClassLoader)null), b = FileSystems.newFileSystem(p, m);
        //@ check a == b;
    }

    public static void wrong_zipFiles_2(Path p, java.util.Map<String,?> m) throws java.io.IOException {
        FileSystem a = FileSystems.newFileSystem(p, (/*@ nullable */ ClassLoader)null), b = FileSystems.newFileSystem(p, m);
        FileSystem c = FileSystems.newFileSystem(p, m, null);
        //@ check c == b;
    }

    public static void wrong_zipUris(URI u, java.util.Map<String,?> m) throws java.io.IOException {
        FileSystem a = FileSystems.newFileSystem(u, m);
        a.close();
        FileSystem b = FileSystems.newFileSystem(u, m, null);
        //@ check a == b;
        b.close();
    }
}
