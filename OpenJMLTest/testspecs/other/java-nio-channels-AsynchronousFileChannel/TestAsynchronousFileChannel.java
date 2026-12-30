import java.nio.channels.*;

public class TestAsynchronousFileChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        size(make());
        wrong_size_1(make());
        wrong_size_2(make());
        lock(make());
        wrong_lock_1(make());
        wrong_lock_2(make());
        badPosition(make());
        wrong_badPosition(make());
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static AsynchronousFileChannel make() throws java.io.IOException {
        return AsynchronousFileChannel.open(java.nio.file.Files.createTempFile("test", null), java.nio.file.StandardOpenOption.WRITE, java.nio.file.StandardOpenOption.DELETE_ON_CLOSE);
    }

    public static void size(AsynchronousFileChannel c) throws java.io.IOException {
        long n = c.size();
        //@ check n >= 0;
        AsynchronousFileChannel d = c.truncate(0);
        //@ check d == c;
    }

    public static void lock(AsynchronousFileChannel c) throws java.io.IOException {
        /*@ nullable */ FileLock k = c.tryLock(2, 5, false);
        if (k != null) {
            long p = k.position();
            //@ check p == 2;
            boolean v = k.isValid(), s = k.isShared();
            //@ check v & !s;
        }
    }

    public static void badPosition(AsynchronousFileChannel c) throws java.io.IOException {
        boolean thrown = false;
        try { c.write(java.nio.ByteBuffer.allocate(4), -1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_size_1(AsynchronousFileChannel c) throws java.io.IOException {
        long n = c.size();
        //@ check !(n >= 0);
    }

    public static void wrong_size_2(AsynchronousFileChannel c) throws java.io.IOException {
        long n = c.size();
        AsynchronousFileChannel d = c.truncate(0);
        //@ check d != c;
    }

    public static void wrong_lock_1(AsynchronousFileChannel c) throws java.io.IOException {
        /*@ nullable */ FileLock k = c.tryLock(2, 5, false);
        if (k != null) {
            long p = k.position();
            //@ check p != 2;
            boolean v = k.isValid(), s = k.isShared();
        }
    }

    public static void wrong_lock_2(AsynchronousFileChannel c) throws java.io.IOException {
        /*@ nullable */ FileLock k = c.tryLock(2, 5, false);
        if (k != null) {
            long p = k.position();
            boolean v = k.isValid(), s = k.isShared();
            //@ check !(v & !s);
        }
    }

    public static void wrong_badPosition(AsynchronousFileChannel c) throws java.io.IOException {
        boolean thrown = false;
        try { c.write(java.nio.ByteBuffer.allocate(4), -1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }
}
