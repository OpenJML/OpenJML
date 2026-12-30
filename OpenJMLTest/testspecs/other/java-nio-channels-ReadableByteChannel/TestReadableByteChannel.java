import java.nio.channels.*;

public class TestReadableByteChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        read(Channels.newChannel(new java.io.ByteArrayInputStream(new byte[4])), java.nio.ByteBuffer.allocate(8));
        wrong_read(Channels.newChannel(new java.io.ByteArrayInputStream(new byte[4])), java.nio.ByteBuffer.allocate(8));
        System.out.println("DONE");
    }

    public static void read(ReadableByteChannel c, java.nio.ByteBuffer b) throws java.io.IOException {
        //@ assume !b.isReadOnly() & b.position() == 0 & b.remaining() == 8;
        int n = c.read(b);
        //@ check -1 <= n <= 8;
    }

    public static void wrong_read(ReadableByteChannel c, java.nio.ByteBuffer b) throws java.io.IOException {
        //@ assume !b.isReadOnly() & b.position() == 0 & b.remaining() == 8;
        int n = c.read(b);
        //@ check !(-1 <= n <= 8);
    }
}
