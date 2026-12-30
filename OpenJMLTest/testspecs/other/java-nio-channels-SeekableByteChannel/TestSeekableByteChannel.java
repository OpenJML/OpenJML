import java.nio.channels.*;
import java.nio.ByteBuffer;
import java.nio.file.*;

public class TestSeekableByteChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        write(channel());
        wrong_write(channel());
        read(channel());
        wrong_read_1(channel());
        wrong_read_2(channel());
        seek(channel());
        wrong_seek_1(channel());
        wrong_seek_2(channel());
        wrong_seek_3(channel());
        badSeek(channel());
        wrong_badSeek_1(channel());
        wrong_badSeek_2(channel());
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static SeekableByteChannel channel() throws java.io.IOException {
        return Files.newByteChannel(Files.createTempFile("jml", "tmp"), StandardOpenOption.READ, StandardOpenOption.WRITE, StandardOpenOption.DELETE_ON_CLOSE);
    }

    public static void write(SeekableByteChannel c) throws java.io.IOException {
        ByteBuffer b = ByteBuffer.wrap(new byte[]{ 1, 2, 3 });
        int n = c.write(b);
        //@ check 0 <= n <= 3 & b.position() == n;
    }

    public static void read(SeekableByteChannel c) throws java.io.IOException {
        ByteBuffer b = ByteBuffer.allocate(4);
        c.position(2);
        int n = c.read(b);
        long p = c.position();
        //@ check n == -1 ==> b.position() == 0 & p == 2;
        //@ check n > 0 ==> b.position() == n & p == 2 + n;
    }

    public static void seek(SeekableByteChannel c) throws java.io.IOException {
        c.position(5);
        long p = c.position();
        //@ check p == 5;
        c.truncate(3);
        p = c.position();
        //@ check p == 3;
        long n = c.size();
        //@ check n >= 0;
    }

    public static void badSeek(SeekableByteChannel c) throws java.io.IOException {
        boolean thrown = false;
        try { c.position(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { c.truncate(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_write(SeekableByteChannel c) throws java.io.IOException {
        ByteBuffer b = ByteBuffer.wrap(new byte[]{ 1, 2, 3 });
        int n = c.write(b);
        //@ check !(0 <= n <= 3 & b.position() == n);
    }

    public static void wrong_read_1(SeekableByteChannel c) throws java.io.IOException {
        ByteBuffer b = ByteBuffer.allocate(4);
        c.position(2);
        int n = c.read(b);
        long p = c.position();
        //@ check !(n == -1 ==> b.position() == 0 & p == 2);
    }

    public static void wrong_read_2(SeekableByteChannel c) throws java.io.IOException {
        ByteBuffer b = ByteBuffer.allocate(4);
        c.position(2);
        int n = c.read(b);
        long p = c.position();
        //@ check !(n > 0 ==> b.position() == n & p == 2 + n);
    }

    public static void wrong_seek_1(SeekableByteChannel c) throws java.io.IOException {
        c.position(5);
        long p = c.position();
        //@ check p != 5;
    }

    public static void wrong_seek_2(SeekableByteChannel c) throws java.io.IOException {
        c.position(5);
        long p = c.position();
        c.truncate(3);
        p = c.position();
        //@ check p != 3;
    }

    public static void wrong_seek_3(SeekableByteChannel c) throws java.io.IOException {
        c.position(5);
        long p = c.position();
        c.truncate(3);
        p = c.position();
        long n = c.size();
        //@ check !(n >= 0);
    }

    public static void wrong_badSeek_1(SeekableByteChannel c) throws java.io.IOException {
        boolean thrown = false;
        try { c.position(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badSeek_2(SeekableByteChannel c) throws java.io.IOException {
        boolean thrown = false;
        try { c.position(-1); } catch (IllegalArgumentException e) { thrown = true; }
        thrown = false;
        try { c.truncate(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }
}
