import java.util.zip.*;
import java.util.*;
import java.nio.*;

public class TestInflater {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        expand(deflated(), new byte[100]);
        expandRange(deflated(), new byte[100]);
        create();
        reset(deflated(), new byte[100]);
        buffers(ByteBuffer.wrap(deflated()), ByteBuffer.allocate(100));
        dictionary(new byte[]{1, 2});
        ended(deflated(), new byte[100]);
        badInput(deflated(), new byte[100]);
        badOutput(deflated(), new byte[100]);
        nullInput(null);
        nullOutput(null);
        readOnly(ByteBuffer.allocate(5).asReadOnlyBuffer());
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc
    static byte[] deflated() {
        byte[] b = new byte[100];
        Deflater d = new Deflater();
        d.setInput(new byte[]{1, 2, 3});
        d.finish();
        int n = d.deflate(b);
        return Arrays.copyOf(b, n);
    }

    public static void expand(byte[] a, byte[] b) {
        try {
            Inflater d = new Inflater();
            d.setInput(a);
            int n = d.inflate(b);
            long w = d.getBytesWritten();
            int r = d.getRemaining();
            boolean x = d.needsInput();
            boolean y = d.needsDictionary();
            d.end();
            //@ check 0 <= n <= b.length && w == n && r >= 0;
        } catch (DataFormatException e) {
        }
    }

    public static void expandRange(byte[] a, byte[] b) {
        try {
            Inflater d = new Inflater();
            d.setInput(a, 0, a.length);
            int n = d.inflate(b, 0, b.length);
            int m = d.inflate(b, 0, b.length);
            long w = d.getBytesWritten();
            d.getTotalOut();
            d.getTotalIn();
            d.getAdler();
            //@ check w == (long)n + m;
        } catch (DataFormatException e) {
        }
    }

    public static void create() {
        Inflater d = new Inflater(true);
        boolean f = d.finished();
        long n = d.getBytesRead();
        //@ check !f && n == 0;
    }

    public static void reset(byte[] a, byte[] b) {
        try {
            Inflater d = new Inflater();
            d.setInput(a);
            d.inflate(b);
            d.reset();
            long n = d.getBytesWritten();
            boolean f = d.finished();
            //@ check n == 0 && !f;
        } catch (DataFormatException e) {
        }
    }

    public static void buffers(ByteBuffer a, ByteBuffer b) {
        try {
            //@ assume a != b && !b.isReadOnly();
            Inflater d = new Inflater();
            d.setInput(a);
            int k = b.remaining();
            int n = d.inflate(b);
            int m = b.remaining();
            //@ check m == k - n;
        } catch (DataFormatException e) {
        }
    }

    public static void dictionary(byte[] a) {
        Inflater d = new Inflater();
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
        Inflater d = new Inflater();
        d.end();
        try {
            d.inflate(b);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (DataFormatException e) {
        }
    }

    public static void badInput(byte[] a, byte[] b) {
        Inflater d = new Inflater();
        try {
            d.setInput(a, 1, a.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void badOutput(byte[] a, byte[] b) {
        Inflater d = new Inflater();
        try {
            d.inflate(b, -1, 1);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        } catch (DataFormatException e) {
        }
    }

    public static void nullInput(byte /*@ nullable */ [] z) {
        //@ assume z == null;
        Inflater d = new Inflater();
        try {
            d.setInput(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullOutput(byte /*@ nullable */ [] z) {
        //@ assume z == null;
        Inflater d = new Inflater();
        try {
            d.inflate(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (DataFormatException e) {
        }
    }

    public static void readOnly(ByteBuffer b) {
        //@ assume b.isReadOnly();
        Inflater d = new Inflater();
        try {
            d.inflate(b);
            //@ unreachable;
        } catch (ReadOnlyBufferException e) {
        } catch (DataFormatException e) {
        }
    }
}
