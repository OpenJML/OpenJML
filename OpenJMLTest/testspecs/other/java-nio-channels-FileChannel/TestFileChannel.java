import java.nio.channels.*;
import java.nio.*;
import java.nio.file.StandardOpenOption;

public class TestFileChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        seek(channel());
        wrong_seek_1(channel());
        wrong_seek_2(channel());
        absolute(channel());
        wrong_absolute_1(channel());
        wrong_absolute_2(channel());
        wrong_badPosition(channel());
        map(channel());
        wrong_map_1(channel());
        wrong_map_2(channel());
        wrong_map_3(channel());
        lock(channel());
        wrong_lock_1(channel());
        wrong_lock_2(channel());
        wrong_lock_3(channel());
        transfer(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        wrong_transfer_1(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        wrong_transfer_2(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        transferPart(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        wrong_transferPart_1(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        wrong_transferPart_2(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        wrong_badTransfer(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2) });
        copy(channel(), channel());
        wrong_copy_1(channel(), channel());
        wrong_copy_2(channel(), channel());
        truncate(channel());
        wrong_truncate(channel());
        lockAll(channel());
        wrong_lockAll_1(channel());
        wrong_lockAll_2(channel());
        tryLockPart(channel());
        wrong_tryLockPart_1(channel());
        wrong_tryLockPart_2(channel());
        openWith(java.util.Set.of(StandardOpenOption.READ, StandardOpenOption.DELETE_ON_CLOSE));
        wrong_openWith(java.util.Set.of(StandardOpenOption.READ, StandardOpenOption.DELETE_ON_CLOSE));
        mode(FileChannel.MapMode.PRIVATE);
        wrong_mode(FileChannel.MapMode.PRIVATE);
        badWriteRange(channel(), new java.nio.ByteBuffer[]{ java.nio.ByteBuffer.allocate(1) }, 1, 1);
        badTransfer(channel(), channel(), -1, 1);
        badPosition(channel(), java.nio.ByteBuffer.allocate(1), -1);
        badMap(channel(), -1, 1);
        badLock(channel(), -1, 1);
        writeRead(readWrite(), ByteBuffer.allocate(3), ByteBuffer.allocate(4));
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static FileChannel readWrite() throws java.io.IOException {
        return FileChannel.open(java.nio.file.Files.createTempFile("TestFileChannel", null), StandardOpenOption.READ, StandardOpenOption.WRITE, StandardOpenOption.DELETE_ON_CLOSE);
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static FileChannel channel() throws java.io.IOException {
        java.io.File f = java.io.File.createTempFile("TestFileChannel", null);
        f.deleteOnExit();
        return FileChannel.open(f.toPath(), java.nio.file.StandardOpenOption.READ, java.nio.file.StandardOpenOption.WRITE);
    }

    // Calls the protected constructor
    abstract static class MyFileChannel extends FileChannel {
        public MyFileChannel() {
            super();
            //@ check this != null;
        }
    }

    public static void seek(FileChannel c) throws java.io.IOException {
        FileChannel d = c.position(5);
        long p = c.position();
        //@ check d == c & p == 5;
        c.write(ByteBuffer.wrap(new byte[]{ 1, 2 }), 0);
        p = c.position();
        //@ check p == 5;
    }

    public static void absolute(FileChannel c) throws java.io.IOException {
        ByteBuffer b = ByteBuffer.allocate(4);
        int n = c.read(b, 100);
        //@ check n == -1 ==> b.position() == 0;
        //@ check n >= 0 ==> b.position() == n;
    }

    public static void map(FileChannel c) throws java.io.IOException {
        MappedByteBuffer m = c.map(FileChannel.MapMode.READ_WRITE, 0, 10);
        //@ check m.capacity() == 10 & m.position() == 0;
        //@ check !m.isReadOnly();
        m.put((byte)1);
        MappedByteBuffer f = m.force();
        //@ check f == m & m.position() == 1;
    }

    public static void lock(FileChannel c) throws java.io.IOException {
        FileLock l = c.lock(3, 4, false);
        //@ check l.isValid() & l.position() == 3 & l.size() == 4;
        l.release();
        //@ check !l.isValid();
        /*@ nullable */ FileLock k = c.tryLock();
        //@ check k != null ==> k.isValid() & k.position() == 0;
    }

    public static void wrong_seek_1(FileChannel c) throws java.io.IOException {
        FileChannel d = c.position(5);
        long p = c.position();
        //@ check !(d == c & p == 5);
    }

    public static void wrong_seek_2(FileChannel c) throws java.io.IOException {
        FileChannel d = c.position(5);
        long p = c.position();
        c.write(ByteBuffer.wrap(new byte[]{ 1, 2 }), 0);
        p = c.position();
        //@ check p != 5;
    }

    public static void wrong_absolute_1(FileChannel c) throws java.io.IOException {
        ByteBuffer b = ByteBuffer.allocate(4);
        int n = c.read(b, 100);
        //@ check !(n == -1 ==> b.position() == 0);
    }

    public static void wrong_absolute_2(FileChannel c) throws java.io.IOException {
        ByteBuffer b = ByteBuffer.allocate(4);
        int n = c.read(b, 100);
        //@ check !(n >= 0 ==> b.position() == n);
    }

    public static void wrong_badPosition(FileChannel c) throws java.io.IOException {
        boolean thrown = false;
        try { c.read(ByteBuffer.allocate(4), -1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_map_1(FileChannel c) throws java.io.IOException {
        MappedByteBuffer m = c.map(FileChannel.MapMode.READ_WRITE, 0, 10);
        //@ check !(m.capacity() == 10 & m.position() == 0);
    }

    public static void wrong_map_2(FileChannel c) throws java.io.IOException {
        MappedByteBuffer m = c.map(FileChannel.MapMode.READ_WRITE, 0, 10);
        //@ check m.isReadOnly();
    }

    public static void wrong_map_3(FileChannel c) throws java.io.IOException {
        MappedByteBuffer m = c.map(FileChannel.MapMode.READ_WRITE, 0, 10);
        m.put((byte)1);
        MappedByteBuffer f = m.force();
        //@ check !(f == m & m.position() == 1);
    }

    public static void wrong_lock_1(FileChannel c) throws java.io.IOException {
        FileLock l = c.lock(3, 4, false);
        //@ check !(l.isValid() & l.position() == 3 & l.size() == 4);
    }

    public static void wrong_lock_2(FileChannel c) throws java.io.IOException {
        FileLock l = c.lock(3, 4, false);
        l.release();
        //@ check l.isValid();
    }

    public static void wrong_lock_3(FileChannel c) throws java.io.IOException {
        FileLock l = c.lock(3, 4, false);
        l.release();
        /*@ nullable */ FileLock k = c.tryLock();
        //@ check !(k != null ==> k.isValid() & k.position() == 0);
    }

    public static void transfer(FileChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.write(b);
        //@ check n >= 0;
        n = c.read(b);
        //@ check n >= -1;
        c.force(true);
    }

    public static void transferPart(FileChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.write(b, 0, b.length);
        //@ check n >= 0;
        n = c.read(b, 0, b.length);
        //@ check n >= -1;
    }

    public static void copy(FileChannel c, FileChannel d) throws java.io.IOException {
        long n = c.transferTo(0, 5, d);
        //@ check 0 <= n & n <= 5;
        n = c.transferFrom(d, 0, 6);
        //@ check 0 <= n & n <= 6;
    }

    public static void truncate(FileChannel c) throws java.io.IOException {
        FileChannel d = c.truncate(3);
        //@ check d == c;
    }

    public static void lockAll(FileChannel c) throws java.io.IOException {
        FileLock k = c.lock();
        long p = k.position();
        //@ check p == 0;
        //-RAC@ check k.size() == Long.MAX_VALUE;
    }

    public static void tryLockPart(FileChannel c) throws java.io.IOException {
        /*@ nullable */ FileLock k = c.tryLock(1, 2, false);
        if (k == null) return;
        long p = k.position(), n = k.size();
        //@ check p == 1;
        //@ check n == 2;
    }

    public static void openWith(java.util.Set<java.nio.file.OpenOption> o) throws java.io.IOException {
        FileChannel c = FileChannel.open(java.nio.file.Files.createTempFile("jml", "tmp"), o);
        boolean b = c.isOpen();
        //@ check b;
        c.close();
    }

    public static void mode(FileChannel.MapMode m) throws java.io.IOException {
        String s = m.toString();
        //@ check s != null;
    }

    public static void wrong_transfer_1(FileChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.write(b);
        //@ check !(n >= 0);
    }

    public static void wrong_transfer_2(FileChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.write(b);
        n = c.read(b);
        //@ check !(n >= -1);
    }

    public static void wrong_transferPart_1(FileChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.write(b, 0, b.length);
        //@ check !(n >= 0);
    }

    public static void wrong_transferPart_2(FileChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.write(b, 0, b.length);
        n = c.read(b, 0, b.length);
        //@ check !(n >= -1);
    }

    public static void wrong_badTransfer(FileChannel c, ByteBuffer[] b) throws java.io.IOException {
        boolean thrown = false;
        try { c.read(b, 1, b.length); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_copy_1(FileChannel c, FileChannel d) throws java.io.IOException {
        long n = c.transferTo(0, 5, d);
        //@ check !(0 <= n & n <= 5);
    }

    public static void wrong_copy_2(FileChannel c, FileChannel d) throws java.io.IOException {
        long n = c.transferTo(0, 5, d);
        n = c.transferFrom(d, 0, 6);
        //@ check !(0 <= n & n <= 6);
    }

    public static void wrong_truncate(FileChannel c) throws java.io.IOException {
        FileChannel d = c.truncate(3);
        //@ check d != c;
    }

    public static void wrong_lockAll_1(FileChannel c) throws java.io.IOException {
        FileLock k = c.lock();
        long p = k.position();
        //@ check p != 0;
    }

    public static void wrong_lockAll_2(FileChannel c) throws java.io.IOException {
        FileLock k = c.lock();
        long p = k.position();
        //-RAC@ check k.size() != Long.MAX_VALUE;
    }

    public static void wrong_tryLockPart_1(FileChannel c) throws java.io.IOException {
        /*@ nullable */ FileLock k = c.tryLock(1, 2, false);
        if (k == null) return;
        long p = k.position(), n = k.size();
        //@ check p != 1;
    }

    public static void wrong_tryLockPart_2(FileChannel c) throws java.io.IOException {
        /*@ nullable */ FileLock k = c.tryLock(1, 2, false);
        if (k == null) return;
        long p = k.position(), n = k.size();
        //@ check n != 2;
    }

    public static void wrong_openWith(java.util.Set<java.nio.file.OpenOption> o) throws java.io.IOException {
        FileChannel c = FileChannel.open(java.nio.file.Files.createTempFile("jml", "tmp"), o);
        boolean b = c.isOpen();
        //@ check !b;
        c.close();
    }

    public static void wrong_mode(FileChannel.MapMode m) throws java.io.IOException {
        String s = m.toString();
        //@ check s == null;
    }

    public static void badWriteRange(FileChannel c, java.nio.ByteBuffer[] b, int o, int n) throws java.io.IOException {
        if (o >= 0 && n >= 0 && n <= b.length - o) return;
        //-RAC@ assume c.isOpen();
        boolean t = false;
        try { long l = c.write(b, o, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void badTransfer(FileChannel c, FileChannel d, long p, long n) throws java.io.IOException {
        if (p >= 0 && n >= 0) return;
        //-RAC@ assume c.isOpen() & d.isOpen() & c != d;
        boolean t0 = false;
        try { long l = c.transferTo(p, n, d); } catch (IllegalArgumentException e) { t0 = true; }
        boolean t1 = false;
        try { long m = c.transferFrom(d, p, n); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t0 & t1;
    }

    public static void badPosition(FileChannel c, java.nio.ByteBuffer b, long p) throws java.io.IOException {
        if (p >= 0) return;
        //-RAC@ assume c.isOpen();
        boolean t = false;
        try { int i = c.write(b, p); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void badMap(FileChannel c, long p, long n) throws java.io.IOException {
        if (p >= 0 && n >= 0) return;
        //-RAC@ assume c.isOpen();
        boolean t = false;
        try { java.nio.MappedByteBuffer b = c.map(FileChannel.MapMode.READ_ONLY, p, n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void badLock(FileChannel c, long p, long n) throws java.io.IOException {
        if (p >= 0 && n >= 0) return;
        //-RAC@ assume c.isOpen();
        boolean t0 = false;
        try { FileLock k = c.lock(p, n, false); } catch (IllegalArgumentException e) { t0 = true; }
        boolean t1 = false;
        try { FileLock l = c.tryLock(p, n, false); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t0 & t1;
    }

    public static void writeRead(FileChannel c, ByteBuffer b, ByteBuffer d) throws java.io.IOException {
        int p = b.position(), n = b.remaining();
        int w = c.write(b);
        //@ check 0 <= w <= n & b.position() == p + w;
        long z = c.size();
        //@ check z >= 0;
        //+RAC@ check z == 3;
        c.position(0L);
        //@ assume !d.isReadOnly();
        int q = d.position(), m = d.remaining();
        int r = c.read(d);
        //@ check -1 <= r <= m & d.position() == q + (r == -1 ? 0 : r);
        long x = c.position();
        //@ check x == (r == -1 ? 0 : r);
        //+RAC@ check r == 3;
    }
}
