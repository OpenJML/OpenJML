import java.util.zip.*;
import java.util.*;
import java.io.*;

public class TestDeflaterInputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        read(new ByteArrayInputStream(new byte[]{1, 2, 3}));
        available(new ByteArrayInputStream(new byte[]{1, 2, 3}));
        closed(new ByteArrayInputStream(new byte[]{1, 2, 3}));
        reset(new ByteArrayInputStream(new byte[]{1, 2, 3}));
        badSize(new ByteArrayInputStream(new byte[]{1, 2, 3}));
        badSkip(new ByteArrayInputStream(new byte[]{1, 2, 3}));
        nullStream(null);
        nullDeflater(null, new ByteArrayInputStream(new byte[]{1, 2, 3}));
        System.out.println("DONE");
    }

    public static void read(InputStream in) {
        try {
            DeflaterInputStream s = new DeflaterInputStream(in);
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
            DeflaterInputStream s = new DeflaterInputStream(in);
            int n = s.available();
            //@ check n >= 0;
        } catch (IOException e) {
        }
    }

    public static void closed(InputStream in) {
        boolean opened = false;
        boolean closed = false;
        try {
            DeflaterInputStream s = new DeflaterInputStream(in);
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
            DeflaterInputStream s = new DeflaterInputStream(in);
            s.reset();
            ok = true;
        } catch (IOException e) {
        }
        //@ check !ok;
    }

    public static void badSize(InputStream in) {
        try {
            new DeflaterInputStream(in, new Deflater(), 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badSkip(InputStream in) {
        try {
            new DeflaterInputStream(in).skip(-1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        } catch (IOException e) {
        }
    }

    public static void nullStream(/*@ nullable */ InputStream z) {
        //@ assume z == null;
        try {
            new DeflaterInputStream(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullDeflater(/*@ nullable */ Deflater z, InputStream in) {
        //@ assume z == null;
        try {
            new DeflaterInputStream(in, z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
