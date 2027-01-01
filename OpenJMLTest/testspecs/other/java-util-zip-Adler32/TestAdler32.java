import java.util.zip.*;
import java.util.*;
import java.nio.ByteBuffer;

public class TestAdler32 {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create();
        update(new Adler32(), new byte[]{1, 2});
        nothing(new Adler32(), new byte[]{1, 2});
        reset(new Adler32());
        buffer(new Adler32(), ByteBuffer.wrap(new byte[]{1, 2}));
        badRange(new Adler32(), new byte[]{1, 2});
        negative(new Adler32(), new byte[]{1, 2});
        nullArray(new Adler32(), null);
        nullBuffer(new Adler32(), null);
        System.out.println("DONE");
    }

    public static void create() {
        Adler32 c = new Adler32();
        long v = c.getValue();
        //@ check v == 1;
    }

    public static void update(Adler32 c, byte[] b) {
        c.update(7);
        c.update(b);
        c.update(b, 0, b.length);
        long v = c.getValue();
        //@ check 0 <= v <= 4294967295L;
    }

    public static void nothing(Adler32 c, byte[] b) {
        long v = c.getValue();
        c.update(b, 0, 0);
        long w = c.getValue();
        //@ check v == w;
    }

    public static void reset(Adler32 c) {
        c.update(5);
        c.reset();
        long v = c.getValue();
        //@ check v == 1;
    }

    public static void buffer(Adler32 c, ByteBuffer b) {
        c.update(b);
        int n = b.remaining();
        //@ check n == 0;
    }

    public static void badRange(Adler32 c, byte[] b) {
        try {
            c.update(b, 1, b.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void negative(Adler32 c, byte[] b) {
        try {
            c.update(b, -1, 1);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void nullArray(Adler32 c, byte /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            c.update(b, 0, 0);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullBuffer(Adler32 c, /*@ nullable */ ByteBuffer b) {
        //@ assume b == null;
        try {
            c.update(b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
