import java.nio.channels.*;
import java.nio.ByteBuffer;

public class TestAsynchronousFileChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        size(make());
        wrong_size_1(make());
        wrong_size_2(make());
        lock(make());
        wrong_lock_1(make());
        wrong_lock_2(make());
        badPosition(make());
        wrong_badPosition(make());
        readFuture(both(), ByteBuffer.allocate(4));
        wrong_readFuture(both(), ByteBuffer.allocate(4));
        writeFuture(both(), ByteBuffer.allocate(4));
        wrong_writeFuture(both(), ByteBuffer.allocate(4));
        badRead(both());
        wrong_badRead(both());
        locks(both());
        wrong_locks(both());
        lockAll(both());
        wrong_lockAll(both());
        tryLockAll(both());
        wrong_tryLockAll(both());
        handlers(both(), ByteBuffer.allocate(4), new Handler<Integer>());
        wrong_handlers(both(), ByteBuffer.allocate(4), new Handler<Integer>());
        readHandler(both(), ByteBuffer.allocate(4), new Handler<Integer>());
        wrong_readHandler(both(), ByteBuffer.allocate(4), new Handler<Integer>());
        lockHandler(both(), new Handler<FileLock>());
        wrong_lockHandler(both(), new Handler<FileLock>());
        lockRegionHandler(both(), new Handler<FileLock>());
        wrong_lockRegionHandler(both(), new Handler<FileLock>());
        openWith(java.util.Set.of(java.nio.file.StandardOpenOption.READ, java.nio.file.StandardOpenOption.DELETE_ON_CLOSE));
        wrong_openWith(java.util.Set.of(java.nio.file.StandardOpenOption.READ, java.nio.file.StandardOpenOption.DELETE_ON_CLOSE));
        badTruncate(channel(), -1);
        badLock(channel(), -1, 1);
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static AsynchronousFileChannel channel() throws java.io.IOException {
        java.io.File f = java.io.File.createTempFile("TestAsynchronousFileChannel", null);
        f.deleteOnExit();
        return AsynchronousFileChannel.open(f.toPath(), java.nio.file.StandardOpenOption.READ, java.nio.file.StandardOpenOption.WRITE);
    }

    // Calls the protected constructor
    abstract static class MyAsynchronousFileChannel extends AsynchronousFileChannel {
        public MyAsynchronousFileChannel() {
            super();
            //@ check this != null;
        }
    }

    static class Handler<V> implements CompletionHandler<V, String> {
        public Handler() { }
        public void completed(/*@ nullable */ V result, /*@ nullable */ String attachment) { }
        public void failed(Throwable exc, /*@ nullable */ String attachment) { }
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static AsynchronousFileChannel both() throws java.io.IOException {
        return AsynchronousFileChannel.open(java.nio.file.Files.createTempFile("test", null), java.nio.file.StandardOpenOption.READ, java.nio.file.StandardOpenOption.WRITE, java.nio.file.StandardOpenOption.DELETE_ON_CLOSE);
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

    public static void readFuture(AsynchronousFileChannel c, ByteBuffer d) throws Exception {
        //@ assume !d.isReadOnly();
        java.util.concurrent.Future<Integer> r = c.read(d, 0);
        //@ check r != null;
    }

    public static void writeFuture(AsynchronousFileChannel c, ByteBuffer b) throws Exception {
        java.util.concurrent.Future<Integer> w = c.write(b, 0);
        //@ check w != null;
        c.force(true);
    }

    public static void badRead(AsynchronousFileChannel c) throws Exception {
        boolean thrown = false;
        try { c.read(ByteBuffer.allocate(4), -1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void locks(AsynchronousFileChannel c) throws Exception {
        java.util.concurrent.Future<FileLock> f = c.lock(0, 5, false);
        //@ check f != null;
        /*@ nullable */ FileLock k = f.get();
        f = c.lock(10, 5, false);
    }

    public static void lockAll(AsynchronousFileChannel c) throws Exception {
        java.util.concurrent.Future<FileLock> f = c.lock();
        //@ check f != null;
        /*@ nullable */ FileLock k = f.get();
    }

    public static void tryLockAll(AsynchronousFileChannel c) throws Exception {
        /*@ nullable */ FileLock k = c.tryLock();
        if (k == null) return;
        long p = k.position();
        //@ check p == 0;
    }

    public static void handlers(AsynchronousFileChannel c, ByteBuffer b, Handler<Integer> h) throws Exception {
        c.write(b, 0, "a", h);
        //@ check h != null;
    }

    public static void readHandler(AsynchronousFileChannel c, ByteBuffer b, Handler<Integer> h) throws Exception {
        //@ assume !b.isReadOnly();
        c.read(b, 0, "a", h);
        //@ check h != null;
    }

    public static void lockHandler(AsynchronousFileChannel c, Handler<FileLock> h) throws Exception {
        c.lock("a", h);
        //@ check h != null;
    }

    public static void lockRegionHandler(AsynchronousFileChannel c, Handler<FileLock> h) throws Exception {
        c.lock(0, 5, false, "a", h);
        //@ check h != null;
    }

    public static void openWith(java.util.Set<java.nio.file.OpenOption> o) throws Exception {
        AsynchronousFileChannel c = AsynchronousFileChannel.open(java.nio.file.Files.createTempFile("test", null), o, null);
        boolean b = c.isOpen();
        //@ check b;
        c.close();
    }

    public static void wrong_readFuture(AsynchronousFileChannel c, ByteBuffer d) throws Exception {
        //@ assume !d.isReadOnly();
        java.util.concurrent.Future<Integer> r = c.read(d, 0);
        //@ check r == null;
    }

    public static void wrong_writeFuture(AsynchronousFileChannel c, ByteBuffer b) throws Exception {
        java.util.concurrent.Future<Integer> w = c.write(b, 0);
        //@ check w == null;
        c.force(true);
    }

    public static void wrong_badRead(AsynchronousFileChannel c) throws Exception {
        boolean thrown = false;
        try { c.read(ByteBuffer.allocate(4), -1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_locks(AsynchronousFileChannel c) throws Exception {
        java.util.concurrent.Future<FileLock> f = c.lock(0, 5, false);
        //@ check f == null;
        /*@ nullable */ FileLock k = f.get();
        f = c.lock(10, 5, false);
    }

    public static void wrong_lockAll(AsynchronousFileChannel c) throws Exception {
        java.util.concurrent.Future<FileLock> f = c.lock();
        //@ check f == null;
        /*@ nullable */ FileLock k = f.get();
    }

    public static void wrong_tryLockAll(AsynchronousFileChannel c) throws Exception {
        /*@ nullable */ FileLock k = c.tryLock();
        if (k == null) return;
        long p = k.position();
        //@ check p != 0;
    }

    public static void wrong_handlers(AsynchronousFileChannel c, ByteBuffer b, Handler<Integer> h) throws Exception {
        c.write(b, 0, "a", h);
        //@ check h == null;
    }

    public static void wrong_readHandler(AsynchronousFileChannel c, ByteBuffer b, Handler<Integer> h) throws Exception {
        //@ assume !b.isReadOnly();
        c.read(b, 0, "a", h);
        //@ check h == null;
    }

    public static void wrong_lockHandler(AsynchronousFileChannel c, Handler<FileLock> h) throws Exception {
        c.lock("a", h);
        //@ check h == null;
    }

    public static void wrong_lockRegionHandler(AsynchronousFileChannel c, Handler<FileLock> h) throws Exception {
        c.lock(0, 5, false, "a", h);
        //@ check h == null;
    }

    public static void wrong_openWith(java.util.Set<java.nio.file.OpenOption> o) throws Exception {
        AsynchronousFileChannel c = AsynchronousFileChannel.open(java.nio.file.Files.createTempFile("test", null), o, null);
        boolean b = c.isOpen();
        //@ check !b;
        c.close();
    }

    public static void badTruncate(AsynchronousFileChannel c, long n) throws Exception {
        if (n >= 0) return;
        boolean t = false;
        try { c.truncate(n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void badLock(AsynchronousFileChannel c, long p, long n) throws Exception {
        if (p >= 0 && n >= 0) return;
        //-RAC@ assume c.isOpen();
        boolean t0 = false;
        try { java.util.concurrent.Future<FileLock> f = c.lock(p, n, false); } catch (IllegalArgumentException e) { t0 = true; }
        boolean t1 = false;
        try { FileLock l = c.tryLock(p, n, false); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t0 & t1;
    }
}
