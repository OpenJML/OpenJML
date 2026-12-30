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
        badPosition(channel());
        wrong_badPosition(channel());
        map(channel());
        wrong_map_1(channel());
        wrong_map_2(channel());
        wrong_map_3(channel());
        lock(channel());
        wrong_lock_1(channel());
        wrong_lock_2(channel());
        wrong_lock_3(channel());
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static FileChannel channel() throws java.io.IOException {
        return FileChannel.open(java.nio.file.Files.createTempFile("jml", "tmp"), StandardOpenOption.READ, StandardOpenOption.WRITE, StandardOpenOption.DELETE_ON_CLOSE);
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

    public static void badPosition(FileChannel c) throws java.io.IOException {
        boolean thrown = false;
        try { c.read(ByteBuffer.allocate(4), -1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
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
}
