import java.io.*;

public class TestPushbackInputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        readUnread();
        unreadTwo();
        unreadAny(bytes(), 4);
        unreadArray();
        full();
        arrayTooLong();
        rangeTooLong();
        badSize(0);
        noMarks();
        closed();
        readRange();
        nullArray();
        wrong_available();
        wrong_unreadAfterSkip();
        System.out.println("DONE");
    }

    // An open stream with the bytes 1, 2, 3
    //-RAC@ ensures \fresh(\result) && \result.initialInputStream() && \result.inputBytes.length == 3;
    //-RAC@ ensures \result.inputBytes[0] == 1 & \result.inputBytes[1] == 2 & \result.inputBytes[2] == 3;
    //@ pure
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static InputStream bytes() {
        return new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
    }

    public static void readUnread() throws java.io.IOException {
        PushbackInputStream s = new PushbackInputStream(bytes());
        int a = s.read();
        //@ check a == 1;
        s.unread(a);
        int b = s.read(), c = s.read();
        //@ check b == 1 & c == 2;
    }

    public static void unreadTwo() throws java.io.IOException {
        PushbackInputStream s = new PushbackInputStream(bytes(), 2);
        int a = s.read(), b = s.read();
        s.unread(b);
        s.unread(a);
        int c = s.read(), d = s.read(), e = s.read();
        //@ check c == 1 & d == 2 & e == 3;
    }

    public static void unreadAny(InputStream in, int n) throws java.io.IOException {
        if (n <= 0) return;
        //-RAC@ assume in.isOpen & in.readPosition < in.inputBytes.length;
        PushbackInputStream s = new PushbackInputStream(in, n);
        int a = s.read();
        s.unread(a);
        int b = s.read();
        //@ check a == b;
    }

    public static void unreadArray() throws java.io.IOException {
        PushbackInputStream s = new PushbackInputStream(bytes(), 2);
        byte[] x = new byte[2];
        x[0] = (byte)s.read();
        x[1] = (byte)s.read();
        s.unread(x);
        int c = s.read();
        s.unread(x, 0, 1);
        int d = s.read(), e = s.read();
        //@ check c == 1 & d == 1 & e == 2;
    }

    public static void full() throws java.io.IOException {
        PushbackInputStream s = new PushbackInputStream(bytes());
        boolean thrown = false;
        int a = s.read(), b = s.read();
        s.unread(b);
        try { s.unread(a); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        int c = s.read();
        //@ check c == 2;
    }

    public static void arrayTooLong() throws java.io.IOException {
        PushbackInputStream s = new PushbackInputStream(bytes());
        boolean thrown = false;
        try { s.unread(new byte[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void rangeTooLong() throws java.io.IOException {
        PushbackInputStream s = new PushbackInputStream(bytes());
        boolean thrown = false;
        try { s.unread(new byte[3], 1, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badSize(int n) throws java.io.IOException {
        boolean thrown = false;
        InputStream in = bytes();
        try { new PushbackInputStream(in, n); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown == (n <= 0);
    }

    public static void noMarks() throws java.io.IOException {
        PushbackInputStream s = new PushbackInputStream(bytes());
        boolean m = s.markSupported(), thrown = false;
        //@ check !m;
        s.mark(5);
        int a = s.read();
        //@ check a == 1;
        try { s.reset(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed() throws java.io.IOException {
        PushbackInputStream s = new PushbackInputStream(bytes());
        s.close();
        boolean r = false, u = false, a = false, k = false, t = false;
        try { s.read(); } catch (IOException e) { r = true; }
        try { s.unread(1); } catch (IOException e) { u = true; }
        try { s.available(); } catch (IOException e) { a = true; }
        try { s.skip(1); } catch (IOException e) { k = true; }
        try { s.transferTo(OutputStream.nullOutputStream()); } catch (IOException e) { t = true; }
        //@ check r & u & a & k & t;
    }

    public static void readRange() throws java.io.IOException {
        PushbackInputStream s = new PushbackInputStream(bytes());
        byte[] x = new byte[4];
        int n = s.read(x, 1, 3);
        //@ check 0 <= n <= 3;
        //@ check n > 0 ==> x[1] == 1;
        //@ check x[0] == 0;
    }

    public static void nullArray() throws java.io.IOException {
        PushbackInputStream s = new PushbackInputStream(bytes());
        boolean thrown = false;
        try { s.read(null, 0, 1); } catch (NullPointerException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_available() throws java.io.IOException {
        PushbackInputStream s = new PushbackInputStream(bytes());
        int n = s.available();
        //@ check n < 3;
    }

    public static void wrong_unreadAfterSkip() throws java.io.IOException {
        PushbackInputStream s = new PushbackInputStream(bytes(), 2);
        long n = s.skip(2);
        //@ check n < 2;
    }
}
