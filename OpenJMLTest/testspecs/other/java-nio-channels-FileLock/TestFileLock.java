import java.nio.channels.*;

public class TestFileLock {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        overlap(lock());
        wrong_overlap_1(lock());
        wrong_overlap_2(lock());
        wrong_overlap_3(lock());
        release(lock());
        wrong_release(lock());
        subclass(file());
        wrong_subclass_1(file());
        wrong_subclass_2(file());
        wrong_subclass_3(file());
        subclassAsynchronous(asynchronousFile());
        wrong_subclassAsynchronous_1(asynchronousFile());
        wrong_subclassAsynchronous_2(asynchronousFile());
        badRange(channel(), -1, 1);
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static FileChannel channel() throws java.io.IOException {
        java.io.File f = java.io.File.createTempFile("TestFileLock", null);
        f.deleteOnExit();
        return FileChannel.open(f.toPath());
    }
    static class BadLock extends FileLock {
        //@ public normal_behavior
        //@   recommends p >= 0 & n >= 0 else IllegalArgumentException;
        //@   recommends n <= Long.MAX_VALUE - p else IllegalArgumentException;
        //@ pure
        public BadLock(FileChannel c, long p, long n) { super(c, p, n, false); }
        // inherits specs
        @org.jmlspecs.annotation.SkipEsc
        public boolean isValid() { return false; }
        // inherits specs
        @org.jmlspecs.annotation.SkipEsc
        public void release() { }
    }

    static class MyLock extends FileLock {
        //@ public behavior
        //@   requires position >= 0 & size >= 0 & size <= Long.MAX_VALUE - position;
        //@   ensures acquiredBy() == c & position() == position & size() == size & isShared() == shared;
        //@   signals_only \nothing;
        public MyLock(FileChannel c, long position, long size, boolean shared) { super(c, position, size, shared); }

        //@ public behavior
        //@   requires position >= 0 & size >= 0 & size <= Long.MAX_VALUE - position;
        //@   ensures acquiredBy() == c & position() == position & size() == size & isShared() == shared;
        //@   signals_only \nothing;
        public MyLock(AsynchronousFileChannel c, long position, long size, boolean shared) { super(c, position, size, shared); }

        //@ also public normal_behavior
        //@   ensures !\result;
        //@ spec_pure
        public boolean isValid() { return false; }

        public void release() { }
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static FileChannel file() throws java.io.IOException {
        return FileChannel.open(java.nio.file.Files.createTempFile("jml", "tmp"), java.nio.file.StandardOpenOption.WRITE, java.nio.file.StandardOpenOption.DELETE_ON_CLOSE);
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static AsynchronousFileChannel asynchronousFile() throws java.io.IOException {
        return AsynchronousFileChannel.open(java.nio.file.Files.createTempFile("jml", "tmp"), java.nio.file.StandardOpenOption.WRITE, java.nio.file.StandardOpenOption.DELETE_ON_CLOSE);
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static FileLock lock() throws java.io.IOException {
        java.io.File f = java.io.File.createTempFile("jml", "tmp");
        f.deleteOnExit();
        return new java.io.RandomAccessFile(f, "rw").getChannel().lock(10, 5, false);
    }

    public static void overlap(FileLock l) throws java.io.IOException {
        long p = l.position(), n = l.size();
        //@ check p >= 0 & n >= 0;
        if (p != 10 || n != 5) return;
        boolean a = l.overlaps(0, 10), b = l.overlaps(0, 11), c = l.overlaps(14, 1), d = l.overlaps(15, 1);
        //@ check !a & b;
        //@ check c & !d;
    }

    public static void release(FileLock l) throws java.io.IOException {
        boolean s = l.isShared();
        Channel c = l.acquiredBy();
        l.release();
        boolean v = l.isValid();
        //@ check !v;
    }

    public static void wrong_overlap_1(FileLock l) throws java.io.IOException {
        long p = l.position(), n = l.size();
        //@ check !(p >= 0 & n >= 0);
    }

    public static void wrong_overlap_2(FileLock l) throws java.io.IOException {
        long p = l.position(), n = l.size();
        if (p != 10 || n != 5) return;
        boolean a = l.overlaps(0, 10), b = l.overlaps(0, 11), c = l.overlaps(14, 1), d = l.overlaps(15, 1);
        //@ check !(!a & b);
    }

    public static void wrong_overlap_3(FileLock l) throws java.io.IOException {
        long p = l.position(), n = l.size();
        if (p != 10 || n != 5) return;
        boolean a = l.overlaps(0, 10), b = l.overlaps(0, 11), c = l.overlaps(14, 1), d = l.overlaps(15, 1);
        //@ check !(c & !d);
    }

    public static void wrong_release(FileLock l) throws java.io.IOException {
        boolean s = l.isShared();
        Channel c = l.acquiredBy();
        l.release();
        boolean v = l.isValid();
        //@ check v;
    }

    public static void subclass(FileChannel c) throws java.io.IOException {
        FileLock k = new MyLock(c, 3, 4, true);
        /*@ nullable */ FileChannel d = k.channel();
        //@ check d == c;
        long p = k.position();
        //@ check p == 3;
        String s = k.toString();
        //@ check s != null;
        k.close();
    }

    public static void subclassAsynchronous(AsynchronousFileChannel c) throws java.io.IOException {
        FileLock k = new MyLock(c, 3, 4, false);
        Channel d = k.acquiredBy();
        //@ check d == c;
        long n = k.size();
        //@ check n == 4;
    }

    public static void wrong_subclass_1(FileChannel c) throws java.io.IOException {
        FileLock k = new MyLock(c, 3, 4, true);
        /*@ nullable */ FileChannel d = k.channel();
        //@ check d != c;
    }

    public static void wrong_subclass_2(FileChannel c) throws java.io.IOException {
        FileLock k = new MyLock(c, 3, 4, true);
        /*@ nullable */ FileChannel d = k.channel();
        long p = k.position();
        //@ check p != 3;
    }

    public static void wrong_subclass_3(FileChannel c) throws java.io.IOException {
        FileLock k = new MyLock(c, 3, 4, true);
        /*@ nullable */ FileChannel d = k.channel();
        long p = k.position();
        String s = k.toString();
        //@ check s == null;
    }

    public static void wrong_subclassAsynchronous_1(AsynchronousFileChannel c) throws java.io.IOException {
        FileLock k = new MyLock(c, 3, 4, false);
        Channel d = k.acquiredBy();
        //@ check d != c;
    }

    public static void wrong_subclassAsynchronous_2(AsynchronousFileChannel c) throws java.io.IOException {
        FileLock k = new MyLock(c, 3, 4, false);
        Channel d = k.acquiredBy();
        long n = k.size();
        //@ check n != 4;
    }

    public static void badRange(FileChannel c, long p, long n) throws java.io.IOException {
        if (p >= 0 && n >= 0) return;
        boolean t = false;
        try { FileLock l = new BadLock(c, p, n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }
}
