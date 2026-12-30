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
        System.out.println("DONE");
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
}
