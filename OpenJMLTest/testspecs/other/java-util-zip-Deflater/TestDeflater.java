import java.util.zip.*;
import java.util.*;
import java.nio.*;

public class TestDeflater {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        compress(new byte[]{1, 2, 3}, new byte[100]);
        compressRange(new byte[]{1, 2, 3}, new byte[100]);
        create();
        settings();
        reset(new byte[]{1, 2, 3}, new byte[100]);
        buffers(ByteBuffer.wrap(new byte[]{1, 2}), ByteBuffer.allocate(100));
        dictionary(new byte[]{1, 2});
        ended(new byte[]{1, 2, 3}, new byte[100]);
        badLevel();
        badStrategy();
        badFlush(new byte[]{1, 2, 3}, new byte[100]);
        badInput(new byte[]{1, 2, 3}, new byte[100]);
        badOutput(new byte[]{1, 2, 3}, new byte[100]);
        nullInput(null);
        nullOutput(null);
        readOnly(ByteBuffer.allocate(5).asReadOnlyBuffer());
        System.out.println("DONE");
    }

    public static void compress(byte[] a, byte[] b) {
        Deflater d = new Deflater();
        d.setInput(a);
        d.finish();
        int n = d.deflate(b);
        long w = d.getBytesWritten();
        long r = d.getBytesRead();
        d.end();
        //@ check 0 <= n <= b.length && w == n && r >= 0;
    }

    public static void compressRange(byte[] a, byte[] b) {
        Deflater d = new Deflater();
        d.setInput(a, 0, a.length);
        int n = d.deflate(b, 0, b.length);
        int m = d.deflate(b, 0, b.length, Deflater.SYNC_FLUSH);
        long w = d.getBytesWritten();
        int k = d.getTotalOut();
        d.getTotalIn();
        d.getAdler();
        //@ check w == (long)n + m;
    }

    public static void create() {
        Deflater d = new Deflater(9, true);
        Deflater c = new Deflater(1);
        boolean f = d.finished();
        long n = c.getBytesRead();
        d.needsInput();
        //@ check !f && n == 0;
    }

    public static void settings() {
        Deflater d = new Deflater();
        d.setLevel(3);
        d.setStrategy(Deflater.FILTERED);
        long n = d.getBytesWritten();
        //@ check n == 0;
    }

    public static void reset(byte[] a, byte[] b) {
        Deflater d = new Deflater();
        d.setInput(a);
        d.finish();
        d.deflate(b);
        d.reset();
        long n = d.getBytesWritten();
        boolean f = d.finished();
        //@ check n == 0 && !f;
    }

    public static void buffers(ByteBuffer a, ByteBuffer b) {
        //@ assume a != b && !b.isReadOnly();
        Deflater d = new Deflater();
        d.setInput(a);
        int k = b.remaining();
        int n = d.deflate(b);
        int m = b.remaining();
        //@ check m == k - n;
    }

    public static void dictionary(byte[] a) {
        Deflater d = new Deflater();
        try {
            d.setDictionary(a);
            d.setDictionary(a, 0, a.length);
            d.setDictionary(ByteBuffer.wrap(a));
            long n = d.getBytesRead();
            //@ check n == 0;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void ended(byte[] a, byte[] b) {
        Deflater d = new Deflater();
        d.end();
        try {
            d.deflate(b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void badLevel() {
        Deflater d = new Deflater();
        try {
            d.setLevel(10);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badStrategy() {
        Deflater d = new Deflater();
        try {
            d.setStrategy(7);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badFlush(byte[] a, byte[] b) {
        Deflater d = new Deflater();
        try {
            d.deflate(b, 0, b.length, 1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badInput(byte[] a, byte[] b) {
        Deflater d = new Deflater();
        try {
            d.setInput(a, 1, a.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void badOutput(byte[] a, byte[] b) {
        Deflater d = new Deflater();
        try {
            d.deflate(b, -1, 1);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void nullInput(byte /*@ nullable */ [] z) {
        //@ assume z == null;
        Deflater d = new Deflater();
        try {
            d.setInput(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullOutput(byte /*@ nullable */ [] z) {
        //@ assume z == null;
        Deflater d = new Deflater();
        try {
            d.deflate(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void readOnly(ByteBuffer b) {
        //@ assume b.isReadOnly();
        Deflater d = new Deflater();
        try {
            d.deflate(b);
            //@ unreachable;
        } catch (ReadOnlyBufferException e) {
        }
    }
}
