import java.nio.channels.*;
import java.nio.ByteBuffer;

public class TestScatteringByteChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        read(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        wrong_read_1(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        wrong_read_2(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        badRead(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2) });
        wrong_badRead(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2) });
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static ScatteringByteChannel channel() throws java.io.IOException {
        return FileChannel.open(java.nio.file.Files.createTempFile("jml", "tmp"), java.nio.file.StandardOpenOption.READ, java.nio.file.StandardOpenOption.DELETE_ON_CLOSE);
    }

    public static void read(ScatteringByteChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.read(b);
        //@ check n >= -1;
        n = c.read(b, 0, b.length);
        //@ check n >= -1;
    }

    public static void badRead(ScatteringByteChannel c, ByteBuffer[] b) throws java.io.IOException {
        boolean thrown = false;
        try { c.read(b, 1, b.length); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_read_1(ScatteringByteChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.read(b);
        //@ check !(n >= -1);
    }

    public static void wrong_read_2(ScatteringByteChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.read(b);
        n = c.read(b, 0, b.length);
        //@ check !(n >= -1);
    }

    public static void wrong_badRead(ScatteringByteChannel c, ByteBuffer[] b) throws java.io.IOException {
        boolean thrown = false;
        try { c.read(b, 1, b.length); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }
}
