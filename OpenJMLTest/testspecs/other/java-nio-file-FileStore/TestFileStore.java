import java.nio.file.*;
import java.nio.file.attribute.*;

public class TestFileStore {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        query(Files.getFileStore(Path.of(".")));
        wrong_query_1(Files.getFileStore(Path.of(".")));
        wrong_query_2(Files.getFileStore(Path.of(".")));
        wrong_query_3(Files.getFileStore(Path.of(".")));
        wrong_query_4(Files.getFileStore(Path.of(".")));
        wrong_query_5(Files.getFileStore(Path.of(".")));
        wrong_query_6(Files.getFileStore(Path.of(".")));
        subclass();
        wrong_subclass();
        System.out.println("DONE");
    }

    static class MyStore extends FileStore {
        public MyStore() { }
        public String name() { return "a"; }
        public String type() { return "b"; }
        public boolean isReadOnly() { return true; }
        public long getTotalSpace() { return 1; }
        public long getUsableSpace() { return 1; }
        public long getUnallocatedSpace() { return 1; }
        public boolean supportsFileAttributeView(Class<? extends FileAttributeView> type) { return false; }
        public boolean supportsFileAttributeView(String name) { return false; }
        public <V extends FileStoreAttributeView> /*@ nullable */ V getFileStoreAttributeView(Class<V> type) { return null; }
        public Object getAttribute(String attribute) { return attribute; }
    }

    public static void query(FileStore s) throws java.io.IOException {
        String n = s.name(), t = s.type();
        //@ check n != null & t != null;
        boolean r = s.isReadOnly();
        long a = s.getTotalSpace();
        //@ check a >= 0;
        long u = s.getUsableSpace();
        //@ check u >= 0;
        long v = s.getUnallocatedSpace();
        //@ check v >= 0;
        long b = s.getBlockSize();
        //@ check b > 0;
        boolean x = s.supportsFileAttributeView("basic");
        boolean y = s.supportsFileAttributeView(BasicFileAttributeView.class);
        Object o = s.getAttribute("totalSpace");
        //@ check o != null;
    }

    public static void wrong_query_1(FileStore s) throws java.io.IOException {
        String n = s.name(), t = s.type();
        //@ check !(n != null & t != null);
    }

    public static void wrong_query_2(FileStore s) throws java.io.IOException {
        String n = s.name(), t = s.type();
        boolean r = s.isReadOnly();
        long a = s.getTotalSpace();
        //@ check !(a >= 0);
    }

    public static void wrong_query_3(FileStore s) throws java.io.IOException {
        String n = s.name(), t = s.type();
        boolean r = s.isReadOnly();
        long a = s.getTotalSpace();
        long u = s.getUsableSpace();
        //@ check !(u >= 0);
    }

    public static void wrong_query_4(FileStore s) throws java.io.IOException {
        String n = s.name(), t = s.type();
        boolean r = s.isReadOnly();
        long a = s.getTotalSpace();
        long u = s.getUsableSpace();
        long v = s.getUnallocatedSpace();
        //@ check !(v >= 0);
    }

    public static void wrong_query_5(FileStore s) throws java.io.IOException {
        String n = s.name(), t = s.type();
        boolean r = s.isReadOnly();
        long a = s.getTotalSpace();
        long u = s.getUsableSpace();
        long v = s.getUnallocatedSpace();
        long b = s.getBlockSize();
        //@ check !(b > 0);
    }

    public static void wrong_query_6(FileStore s) throws java.io.IOException {
        String n = s.name(), t = s.type();
        boolean r = s.isReadOnly();
        long a = s.getTotalSpace();
        long u = s.getUsableSpace();
        long v = s.getUnallocatedSpace();
        long b = s.getBlockSize();
        boolean x = s.supportsFileAttributeView("basic");
        boolean y = s.supportsFileAttributeView(BasicFileAttributeView.class);
        Object o = s.getAttribute("totalSpace");
        //@ check o == null;
    }

    public static void subclass() throws java.io.IOException {
        FileStore s = new MyStore();
        long n = s.getTotalSpace();
        //@ check n >= 0;
        /*@ nullable */ FileStoreAttributeView v = s.getFileStoreAttributeView(FileStoreAttributeView.class);
    }

    public static void wrong_subclass() throws java.io.IOException {
        FileStore s = new MyStore();
        long n = s.getTotalSpace();
        //@ check !(n >= 0);
        /*@ nullable */ FileStoreAttributeView v = s.getFileStoreAttributeView(FileStoreAttributeView.class);
    }
}
