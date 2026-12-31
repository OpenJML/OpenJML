import java.nio.channels.*;
import java.nio.ByteBuffer;

public class TestGatheringByteChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        write(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        wrong_write_1(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        wrong_write_2(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        badWrite(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2) });
        wrong_badWrite(channel(), new ByteBuffer[]{ ByteBuffer.allocate(2) });
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static GatheringByteChannel channel() throws java.io.IOException {
        return FileChannel.open(java.nio.file.Files.createTempFile("jml", "tmp"), java.nio.file.StandardOpenOption.WRITE, java.nio.file.StandardOpenOption.DELETE_ON_CLOSE);
    }

    public static void write(GatheringByteChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.write(b);
        //@ check n >= 0;
        n = c.write(b, 0, b.length);
        //@ check n >= 0;
    }

    public static void badWrite(GatheringByteChannel c, ByteBuffer[] b) throws java.io.IOException {
        boolean thrown = false;
        try { c.write(b, 1, b.length); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_write_1(GatheringByteChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.write(b);
        //@ check !(n >= 0);
    }

    public static void wrong_write_2(GatheringByteChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.write(b);
        n = c.write(b, 0, b.length);
        //@ check !(n >= 0);
    }

    public static void wrong_badWrite(GatheringByteChannel c, ByteBuffer[] b) throws java.io.IOException {
        boolean thrown = false;
        try { c.write(b, 1, b.length); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }
}
