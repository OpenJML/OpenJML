import java.util.zip.*;
import java.util.*;
import java.io.*;

public class TestGZIPInputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        read(zipped());
        available(zipped());
        closed(zipped());
        reset(zipped());
        badSize(zipped());
        nullStream(null);
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc
    static InputStream zipped() {
        try {
            ByteArrayOutputStream b = new ByteArrayOutputStream();
            GZIPOutputStream s = new GZIPOutputStream(b);
            s.write(new byte[]{1, 2, 3});
            s.close();
            return new ByteArrayInputStream(b.toByteArray());
        } catch (IOException e) {
            throw new RuntimeException(e);
        }
    }

    public static void read(InputStream in) {
        try {
            GZIPInputStream s = new GZIPInputStream(in);
            int b = s.read();
            byte[] a = new byte[10];
            int n = s.read(a, 1, 5);
            long k = s.skip(3);
            boolean m = s.markSupported();
            s.mark(5);
            s.close();
            //@ check -1 <= b <= 255 && n <= 5 && k <= 3 && !m;
        } catch (IOException e) {
        }
    }

    public static void available(InputStream in) {
        try {
            GZIPInputStream s = new GZIPInputStream(in);
            int n = s.available();
            //@ check n >= 0;
        } catch (IOException e) {
        }
    }

    public static void closed(InputStream in) {
        boolean opened = false;
        boolean closed = false;
        try {
            GZIPInputStream s = new GZIPInputStream(in);
            s.close();
            closed = true;
            s.read();
            //@ unreachable;
        } catch (IOException e) {
        }
    }

    public static void reset(InputStream in) {
        boolean ok = false;
        try {
            GZIPInputStream s = new GZIPInputStream(in);
            s.reset();
            ok = true;
        } catch (IOException e) {
        }
        //@ check !ok;
    }

    public static void badSize(InputStream in) {
        try {
            new GZIPInputStream(in, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        } catch (IOException e) {
        }
    }

    public static void nullStream(/*@ nullable */ InputStream z) {
        //@ assume z == null;
        try {
            new GZIPInputStream(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException e) {
        }
    }
}
