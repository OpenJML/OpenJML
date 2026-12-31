import java.io.*;

public class TestSequenceInputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        two((byte)5, (byte)6);
        marks();
        nested();
        readRange();
        transfer();
        closed();
        wrong_ofEnumeration();
        System.out.println("DONE");
    }

    // An open stream with the byte b
    //-RAC@ ensures \fresh(\result) && \result.initialInputStream();
    //-RAC@ ensures \result.inputBytes.length == 1 && \result.inputBytes[0] == b;
    //@ pure
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static InputStream one(byte b) {
        return new ByteArrayInputStream(new byte[]{ b });
    }

    public static void two(byte a, byte b) throws java.io.IOException {
        SequenceInputStream s = new SequenceInputStream(one(a), one(b));
        int x = s.read(), y = s.read(), z = s.read();
        //@ check x == (a >= 0 ? a : a + 256);
        //@ check y == (b >= 0 ? b : b + 256);
        //@ check z == -1;
    }

    public static void marks() throws java.io.IOException {
        SequenceInputStream s = new SequenceInputStream(one((byte)5), one((byte)6));
        boolean m = s.markSupported();
        //@ check !m;
    }

    public static void nested() throws java.io.IOException {
        SequenceInputStream s = new SequenceInputStream(one((byte)5), new SequenceInputStream(one((byte)6), one((byte)7)));
        int x = s.read(), y = s.read(), z = s.read();
        //@ check x == 5 & y == 6 & z == 7;
    }

    public static void readRange() throws java.io.IOException {
        SequenceInputStream s = new SequenceInputStream(one((byte)5), one((byte)6));
        byte[] x = new byte[4];
        int n = s.read(x, 1, 3);
        //@ check 0 <= n <= 2;
        //@ check n > 0 ==> x[1] == 5;
    }

    public static void transfer() throws java.io.IOException {
        SequenceInputStream s = new SequenceInputStream(one((byte)5), one((byte)6));
        long n = s.transferTo(OutputStream.nullOutputStream());
        int x = s.read();
        //@ check n == 2 & x == -1;
    }

    public static void closed() throws java.io.IOException {
        SequenceInputStream s = new SequenceInputStream(one((byte)5), one((byte)6));
        s.close();
        int n = s.read(), a = s.available();
        //@ check n >= -1 & a >= 0;
    }

    public static void wrong_ofEnumeration() throws java.io.IOException {
        SequenceInputStream s = new SequenceInputStream(java.util.Collections.enumeration(java.util.List.of(one((byte)5))));
        int n = s.available();
        //@ check n == 0;
    }
}
