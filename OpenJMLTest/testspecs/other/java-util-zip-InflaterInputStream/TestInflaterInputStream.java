import java.util.zip.*;
import java.util.*;
import java.io.*;

public class TestInflaterInputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        read(new DeflaterInputStream(new ByteArrayInputStream(new byte[]{1, 2, 3})));
        available(new DeflaterInputStream(new ByteArrayInputStream(new byte[]{1, 2, 3})));
        closed(new DeflaterInputStream(new ByteArrayInputStream(new byte[]{1, 2, 3})));
        reset(new DeflaterInputStream(new ByteArrayInputStream(new byte[]{1, 2, 3})));
        badSize(new DeflaterInputStream(new ByteArrayInputStream(new byte[]{1, 2, 3})));
        badSkip(new DeflaterInputStream(new ByteArrayInputStream(new byte[]{1, 2, 3})));
        nullStream(null);
        nullInflater(null, new DeflaterInputStream(new ByteArrayInputStream(new byte[]{1, 2, 3})));
        System.out.println("DONE");
    }

    public static void read(InputStream in) {
        try {
            InflaterInputStream s = new InflaterInputStream(in, new Inflater());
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
            InflaterInputStream s = new InflaterInputStream(in, new Inflater());
            int n = s.available();
            //@ check n >= 0;
        } catch (IOException e) {
        }
    }

    public static void closed(InputStream in) {
        boolean opened = false;
        boolean closed = false;
        try {
            InflaterInputStream s = new InflaterInputStream(in, new Inflater());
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
            InflaterInputStream s = new InflaterInputStream(in, new Inflater());
            s.reset();
            ok = true;
        } catch (IOException e) {
        }
        //@ check !ok;
    }

    public static void badSize(InputStream in) {
        try {
            new InflaterInputStream(in, new Inflater(), 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badSkip(InputStream in) {
        try {
            new InflaterInputStream(in).skip(-1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        } catch (IOException e) {
        }
    }

    public static void nullStream(/*@ nullable */ InputStream z) {
        //@ assume z == null;
        try {
            new InflaterInputStream(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullInflater(/*@ nullable */ Inflater z, InputStream in) {
        //@ assume z == null;
        try {
            new InflaterInputStream(in, z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
