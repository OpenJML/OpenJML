import java.util.zip.*;
import java.util.*;
import java.io.*;

public class TestInflaterOutputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        write0(new ByteArrayOutputStream(), deflated());
        write1(new ByteArrayOutputStream(), deflated());
        write2(new ByteArrayOutputStream(), deflated());
        flush(new ByteArrayOutputStream(), deflated());
        finish(new ByteArrayOutputStream(), deflated());
        byByte(new ByteArrayOutputStream(), deflated());
        badRange(new ByteArrayOutputStream(), deflated());
        closed(new ByteArrayOutputStream(), deflated());
        badSize(new ByteArrayOutputStream());
        nullStream(null);
        nullInflater(null, new ByteArrayOutputStream());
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

    public static void write0(OutputStream out, byte[] a) {
        try {
            InflaterOutputStream s = new InflaterOutputStream(out);
            s.write(a, 0, a.length);
            //-RAC@ check s.isOpen;
            s.close();
            //-RAC@ check !s.isOpen && !out.isOpen;
        } catch (IOException e) {
        }
    }

    public static void write1(OutputStream out, byte[] a) {
        try {
            InflaterOutputStream s = new InflaterOutputStream(out, new Inflater());
            s.write(a, 0, a.length);
            //-RAC@ check s.isOpen;
            s.close();
            //-RAC@ check !s.isOpen && !out.isOpen;
        } catch (IOException e) {
        }
    }

    public static void write2(OutputStream out, byte[] a) {
        try {
            InflaterOutputStream s = new InflaterOutputStream(out, new Inflater(), 100);
            s.write(a, 0, a.length);
            //-RAC@ check s.isOpen;
            s.close();
            //-RAC@ check !s.isOpen && !out.isOpen;
        } catch (IOException e) {
        }
    }

    public static void flush(OutputStream out, byte[] a) {
        try {
            InflaterOutputStream s = new InflaterOutputStream(out);
            s.flush();
            //-RAC@ check s.isOpen;
        } catch (IOException e) {
        }
    }

    public static void finish(OutputStream out, byte[] a) {
        try {
            InflaterOutputStream s = new InflaterOutputStream(out);
            s.finish();
            //-RAC@ check s.isOpen;
        } catch (IOException e) {
        }
    }

    public static void byByte(OutputStream out, byte[] a) {
        try {
            InflaterOutputStream s = new InflaterOutputStream(out);
            if (a.length > 0) s.write(a[0]);
            //-RAC@ check s.isOpen;
        } catch (IOException e) {
        }
    }

    public static void badRange(OutputStream out, byte[] a) {
        try {
            InflaterOutputStream s = new InflaterOutputStream(out);
            s.write(a, 1, a.length);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        } catch (IOException e) {
        }
    }

    public static void closed(OutputStream out, byte[] a) {
        //@ assume a.length > 0;
        try {
            InflaterOutputStream s = new InflaterOutputStream(out);
            s.close();
            s.write(a, 0, 1);
            //@ unreachable;
        } catch (IOException e) {
        }
    }

    public static void badSize(OutputStream out) {
        try {
            new InflaterOutputStream(out, new Inflater(), 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullStream(/*@ nullable */ OutputStream z) {
        //@ assume z == null;
        try {
            new InflaterOutputStream(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullInflater(/*@ nullable */ Inflater z, OutputStream out) {
        //@ assume z == null;
        try {
            new InflaterOutputStream(out, z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
