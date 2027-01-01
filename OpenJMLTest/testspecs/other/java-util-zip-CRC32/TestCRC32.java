import java.util.zip.*;
import java.util.*;
import java.nio.ByteBuffer;

public class TestCRC32 {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create();
        update(new CRC32(), new byte[]{1, 2});
        nothing(new CRC32(), new byte[]{1, 2});
        reset(new CRC32());
        buffer(new CRC32(), ByteBuffer.wrap(new byte[]{1, 2}));
        badRange(new CRC32(), new byte[]{1, 2});
        negative(new CRC32(), new byte[]{1, 2});
        nullArray(new CRC32(), null);
        nullBuffer(new CRC32(), null);
        System.out.println("DONE");
    }

    public static void create() {
        CRC32 c = new CRC32();
        long v = c.getValue();
        //@ check v == 0;
    }

    public static void update(CRC32 c, byte[] b) {
        c.update(7);
        c.update(b);
        c.update(b, 0, b.length);
        long v = c.getValue();
        //@ check 0 <= v <= 4294967295L;
    }

    public static void nothing(CRC32 c, byte[] b) {
        long v = c.getValue();
        c.update(b, 0, 0);
        long w = c.getValue();
        //@ check v == w;
    }

    public static void reset(CRC32 c) {
        c.update(5);
        c.reset();
        long v = c.getValue();
        //@ check v == 0;
    }

    public static void buffer(CRC32 c, ByteBuffer b) {
        c.update(b);
        int n = b.remaining();
        //@ check n == 0;
    }

    public static void badRange(CRC32 c, byte[] b) {
        try {
            c.update(b, 1, b.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void negative(CRC32 c, byte[] b) {
        try {
            c.update(b, -1, 1);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void nullArray(CRC32 c, byte /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            c.update(b, 0, 0);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullBuffer(CRC32 c, /*@ nullable */ ByteBuffer b) {
        //@ assume b == null;
        try {
            c.update(b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
