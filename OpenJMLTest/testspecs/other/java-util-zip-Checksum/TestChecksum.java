import java.util.zip.*;
import java.util.*;
import java.nio.ByteBuffer;

public class TestChecksum {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        update(new CRC32(), new byte[]{1, 2}, ByteBuffer.wrap(new byte[]{1, 2}));
        nullArray(new CRC32(), null);
        nullBuffer(new CRC32(), null);
        System.out.println("DONE");
    }

    public static void update(Checksum c, byte[] b, ByteBuffer u) {
        c.update(1);
        c.update(b);
        c.update(b, 0, 1 <= b.length ? 1 : 0);
        c.update(u);
        int n = u.remaining();
        long v = c.getValue();
        long w = c.getValue();
        c.reset();
        //@ check n == 0 && v == w;
    }

    public static void nullArray(Checksum c, byte /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            c.update(b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullBuffer(Checksum c, /*@ nullable */ ByteBuffer b) {
        //@ assume b == null;
        try {
            c.update(b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
