import java.nio.channels.*;

public class TestWritableByteChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        write(Channels.newChannel(new java.io.ByteArrayOutputStream()), java.nio.ByteBuffer.allocate(8));
        wrong_write(Channels.newChannel(new java.io.ByteArrayOutputStream()), java.nio.ByteBuffer.allocate(8));
        System.out.println("DONE");
    }

    public static void write(WritableByteChannel c, java.nio.ByteBuffer b) throws java.io.IOException {
        //@ assume b.position() == 0 & b.remaining() == 8;
        int n = c.write(b);
        //@ check 0 <= n <= 8;
    }

    public static void wrong_write(WritableByteChannel c, java.nio.ByteBuffer b) throws java.io.IOException {
        //@ assume b.position() == 0 & b.remaining() == 8;
        int n = c.write(b);
        //@ check !(0 <= n <= 8);
    }
}
