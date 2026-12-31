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
        subclass();
        wrong_subclass();
        principals(FileSystems.getDefault());
        wrong_principals(FileSystems.getDefault());
        close(FileSystems.getDefault());
        System.out.println("DONE");
    }

    static class MySystem extends FileSystem {
        public MySystem() { }
        @org.jmlspecs.annotation.SkipEsc
        public java.nio.file.spi.FileSystemProvider provider() { return FileSystems.getDefault().provider(); }
        @org.jmlspecs.annotation.SkipEsc
        public void close() { }
        public boolean isOpen() { return true; }
        public boolean isReadOnly() { return true; }
        public String getSeparator() { return "/"; }
        public Iterable<Path> getRootDirectories() { return FileSystems.getDefault().getRootDirectories(); }
        public Iterable<FileStore> getFileStores() { return FileSystems.getDefault().getFileStores(); }
        public java.util.Set<String> supportedFileAttributeViews() { return FileSystems.getDefault().supportedFileAttributeViews(); }
        public Path getPath(String first, String... more) { return Path.of(first, more); }
        public PathMatcher getPathMatcher(String syntaxAndPattern) { return FileSystems.getDefault().getPathMatcher(syntaxAndPattern); }
        public java.nio.file.attribute.UserPrincipalLookupService getUserPrincipalLookupService() { throw new UnsupportedOperationException(); }
        public WatchService newWatchService() throws java.io.IOException { return FileSystems.getDefault().newWatchService(); }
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

    public static void subclass() throws java.io.IOException {
        FileSystem f = new MySystem();
        String s = f.getSeparator();
        //@ check s == f.getSeparator();
    }

    public static void principals(FileSystem f) throws java.io.IOException {
        java.nio.file.attribute.UserPrincipalLookupService s = f.getUserPrincipalLookupService();
        //@ check s != null;
    }

    public static void wrong_subclass() throws java.io.IOException {
        FileSystem f = new MySystem();
        String s = f.getSeparator();
        //@ check s != f.getSeparator();
    }

    public static void wrong_principals(FileSystem f) throws java.io.IOException {
        java.nio.file.attribute.UserPrincipalLookupService s = f.getUserPrincipalLookupService();
        //@ check s == null;
    }

    public static void close(FileSystem f) throws java.io.IOException {
        boolean closed = false;
        try { f.close(); closed = true; } catch (UnsupportedOperationException e) { }
        //@ check closed ==> !f.isOpen();
        //+RAC@ check !closed;
    }
}
