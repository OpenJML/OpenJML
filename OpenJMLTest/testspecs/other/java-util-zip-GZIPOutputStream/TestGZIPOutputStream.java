import java.util.zip.*;
import java.util.*;
import java.io.*;

public class TestGZIPOutputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        write0(new ByteArrayOutputStream(), new byte[]{1, 2, 3});
        write1(new ByteArrayOutputStream(), new byte[]{1, 2, 3});
        write2(new ByteArrayOutputStream(), new byte[]{1, 2, 3});
        write3(new ByteArrayOutputStream(), new byte[]{1, 2, 3});
        flush(new ByteArrayOutputStream(), new byte[]{1, 2, 3});
        finish(new ByteArrayOutputStream(), new byte[]{1, 2, 3});
        byByte(new ByteArrayOutputStream(), new byte[]{1, 2, 3});
        badRange(new ByteArrayOutputStream(), new byte[]{1, 2, 3});
        badSize(new ByteArrayOutputStream());
        nullStream(null);
        System.out.println("DONE");
    }

    public static void write0(OutputStream out, byte[] a) {
        try {
            GZIPOutputStream s = new GZIPOutputStream(out);
            s.write(a, 0, a.length);
            //-RAC@ check s.isOpen;
            s.close();
            //-RAC@ check !s.isOpen && !out.isOpen;
        } catch (IOException e) {
        }
    }

    public static void write1(OutputStream out, byte[] a) {
        try {
            GZIPOutputStream s = new GZIPOutputStream(out, true);
            s.write(a, 0, a.length);
            //-RAC@ check s.isOpen;
            s.close();
            //-RAC@ check !s.isOpen && !out.isOpen;
        } catch (IOException e) {
        }
    }

    public static void write2(OutputStream out, byte[] a) {
        try {
            GZIPOutputStream s = new GZIPOutputStream(out, 100, true);
            s.write(a, 0, a.length);
            //-RAC@ check s.isOpen;
            s.close();
            //-RAC@ check !s.isOpen && !out.isOpen;
        } catch (IOException e) {
        }
    }

    public static void write3(OutputStream out, byte[] a) {
        try {
            GZIPOutputStream s = new GZIPOutputStream(out, 100);
            s.write(a, 0, a.length);
            //-RAC@ check s.isOpen;
            s.close();
            //-RAC@ check !s.isOpen && !out.isOpen;
        } catch (IOException e) {
        }
    }

    public static void flush(OutputStream out, byte[] a) {
        try {
            GZIPOutputStream s = new GZIPOutputStream(out);
            s.flush();
            //-RAC@ check s.isOpen;
        } catch (IOException e) {
        }
    }

    public static void finish(OutputStream out, byte[] a) {
        try {
            GZIPOutputStream s = new GZIPOutputStream(out);
            s.finish();
            //-RAC@ check s.isOpen;
        } catch (IOException e) {
        }
    }

    public static void byByte(OutputStream out, byte[] a) {
        try {
            GZIPOutputStream s = new GZIPOutputStream(out);
            if (a.length > 0) s.write(a[0]);
            //-RAC@ check s.isOpen;
        } catch (IOException e) {
        }
    }

    public static void badRange(OutputStream out, byte[] a) {
        try {
            GZIPOutputStream s = new GZIPOutputStream(out);
            s.write(a, 1, a.length);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        } catch (IOException e) {
        }
    }

    public static void badSize(OutputStream out) {
        try {
            new GZIPOutputStream(out, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        } catch (IOException e) {
        }
    }

    public static void nullStream(/*@ nullable */ OutputStream z) {
        //@ assume z == null;
        try {
            new GZIPOutputStream(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException e) {
        }
    }
}
