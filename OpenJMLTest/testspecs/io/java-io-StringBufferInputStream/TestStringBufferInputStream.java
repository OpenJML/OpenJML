import java.io.*;

public class TestStringBufferInputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        readAll();
        resetRead("xy");
        lowBits();
        skipRead();
        readRange();
        System.out.println("DONE");
    }

    public static void readAll() throws java.io.IOException {
        StringBufferInputStream s = new StringBufferInputStream("ab");
        int n = s.available(), a = s.read(), b = s.read(), c = s.read();
        //@ check n == 2 & a == 'a' & b == 'b' & c == -1;
    }

    public static void resetRead(String t) throws java.io.IOException {
        if (t.length() == 0) return;
        StringBufferInputStream s = new StringBufferInputStream(t);
        int a = s.read();
        s.reset();
        int b = s.read();
        //@ check a == b & a == t.charAt(0) % 256;
    }

    public static void lowBits() throws java.io.IOException {
        StringBufferInputStream s = new StringBufferInputStream("\u0141");
        int a = s.read();
        //@ check a == 0x41;
    }

    public static void skipRead() throws java.io.IOException {
        StringBufferInputStream s = new StringBufferInputStream("abcd");
        long n = s.skip(2), m = s.skip(-1);
        int c = s.read();
        //@ check n == 2 & m == 0 & c == 'c';
        long k = s.skip(5);
        int a = s.available();
        //@ check k == 1 & a == 0;
    }

    public static void readRange() throws java.io.IOException {
        StringBufferInputStream s = new StringBufferInputStream("abc");
        byte[] x = new byte[5];
        int n = s.read(x, 1, 4);
        int a = s.available(), e = s.read(x, 0, 2);
        //@ check n == 3 & a == 0 & e == -1;
    }
}
