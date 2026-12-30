import java.nio.file.*;

public class TestFileSystem {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        query(FileSystems.getDefault());
        wrong_query_1(FileSystems.getDefault());
        wrong_query_2(FileSystems.getDefault());
        wrong_query_3(FileSystems.getDefault());
        wrong_query_4(FileSystems.getDefault());
        make(FileSystems.getDefault());
        wrong_make_1(FileSystems.getDefault());
        wrong_make_2(FileSystems.getDefault());
        wrong_make_3(FileSystems.getDefault());
        System.out.println("DONE");
    }

    public static void query(FileSystem f) throws java.io.IOException {
        String s = f.getSeparator();
        //@ check s == f.getSeparator();
        boolean o = f.isOpen(), r = f.isReadOnly();
        //@ check o == f.isOpen();
        java.nio.file.spi.FileSystemProvider p = f.provider();
        //@ check p == f.provider();
        Iterable<Path> d = f.getRootDirectories();
        Iterable<FileStore> i = f.getFileStores();
        java.util.Set<String> v = f.supportedFileAttributeViews();
        //@ check d != null & i != null & v != null;
    }

    public static void make(FileSystem f) throws java.io.IOException {
        Path p = f.getPath("a", "b");
        //@ check p != null;
        PathMatcher m = f.getPathMatcher("glob:*");
        //@ check m != null;
        WatchService w = f.newWatchService();
        //@ check w != null;
        w.close();
    }

    public static void wrong_query_1(FileSystem f) throws java.io.IOException {
        String s = f.getSeparator();
        //@ check s != f.getSeparator();
    }

    public static void wrong_query_2(FileSystem f) throws java.io.IOException {
        String s = f.getSeparator();
        boolean o = f.isOpen(), r = f.isReadOnly();
        //@ check o != f.isOpen();
    }

    public static void wrong_query_3(FileSystem f) throws java.io.IOException {
        String s = f.getSeparator();
        boolean o = f.isOpen(), r = f.isReadOnly();
        java.nio.file.spi.FileSystemProvider p = f.provider();
        //@ check p != f.provider();
    }

    public static void wrong_query_4(FileSystem f) throws java.io.IOException {
        String s = f.getSeparator();
        boolean o = f.isOpen(), r = f.isReadOnly();
        java.nio.file.spi.FileSystemProvider p = f.provider();
        Iterable<Path> d = f.getRootDirectories();
        Iterable<FileStore> i = f.getFileStores();
        java.util.Set<String> v = f.supportedFileAttributeViews();
        //@ check !(d != null & i != null & v != null);
    }

    public static void wrong_make_1(FileSystem f) throws java.io.IOException {
        Path p = f.getPath("a", "b");
        //@ check p == null;
    }

    public static void wrong_make_2(FileSystem f) throws java.io.IOException {
        Path p = f.getPath("a", "b");
        PathMatcher m = f.getPathMatcher("glob:*");
        //@ check m == null;
    }

    public static void wrong_make_3(FileSystem f) throws java.io.IOException {
        Path p = f.getPath("a", "b");
        PathMatcher m = f.getPathMatcher("glob:*");
        WatchService w = f.newWatchService();
        //@ check w == null;
    }
}
