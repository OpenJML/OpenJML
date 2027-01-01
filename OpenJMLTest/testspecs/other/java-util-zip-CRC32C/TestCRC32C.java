import java.util.zip.*;
import java.util.*;
import java.nio.ByteBuffer;

public class TestCRC32C {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create();
        update(new CRC32C(), new byte[]{1, 2});
        nothing(new CRC32C(), new byte[]{1, 2});
        reset(new CRC32C());
        buffer(new CRC32C(), ByteBuffer.wrap(new byte[]{1, 2}));
        badRange(new CRC32C(), new byte[]{1, 2});
        negative(new CRC32C(), new byte[]{1, 2});
        nullArray(new CRC32C(), null);
        nullBuffer(new CRC32C(), null);
        System.out.println("DONE");
    }

    public static void create() {
        CRC32C c = new CRC32C();
        long v = c.getValue();
        //@ check v == 0;
    }

    public static void update(CRC32C c, byte[] b) {
        c.update(7);
        c.update(b);
        c.update(b, 0, b.length);
        long v = c.getValue();
        //@ check 0 <= v <= 4294967295L;
    }

    public static void nothing(CRC32C c, byte[] b) {
        long v = c.getValue();
        c.update(b, 0, 0);
        long w = c.getValue();
        //@ check v == w;
    }

    public static void reset(CRC32C c) {
        c.update(5);
        c.reset();
        long v = c.getValue();
        //@ check v == 0;
    }

    public static void buffer(CRC32C c, ByteBuffer b) {
        c.update(b);
        int n = b.remaining();
        //@ check n == 0;
    }

    public static void badRange(CRC32C c, byte[] b) {
        try {
            c.update(b, 1, b.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void negative(CRC32C c, byte[] b) {
        try {
            c.update(b, -1, 1);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void nullArray(CRC32C c, byte /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            c.update(b, 0, 0);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullBuffer(CRC32C c, /*@ nullable */ ByteBuffer b) {
        //@ assume b == null;
        try {
            c.update(b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
