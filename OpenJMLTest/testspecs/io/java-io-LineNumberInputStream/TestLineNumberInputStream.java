import java.io.*;

public class TestLineNumberInputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        setGet(7);
        readCounts();
        markReset(new LineNumberInputStream(lines()));
        others(new LineNumberInputStream(lines()));
        wrong_secondLine();
        System.out.println("DONE");
    }

    //-RAC@ ensures \fresh(\result) && \result.initialInputStream() && \result.throwsIfClosed == false;
    //@ pure
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static InputStream lines() {
        return new ByteArrayInputStream(new byte[]{ 'a', '\r', '\n', 'b' });
    }

    public static void setGet(int n) throws java.io.IOException {
        LineNumberInputStream s = new LineNumberInputStream(lines());
        int a = s.getLineNumber();
        s.setLineNumber(n);
        int b = s.getLineNumber();
        //@ check a == 0 & b == n;
    }

    public static void readCounts() throws java.io.IOException {
        LineNumberInputStream s = new LineNumberInputStream(lines());
        int c = s.read(), n = s.getLineNumber();
        //@ check n == (c == '\n' ? 1 : 0) & c != '\r';
        int d = s.read(), m = s.getLineNumber();
        //@ check m == n + (d == '\n' ? 1 : 0);
    }

    public static void markReset(LineNumberInputStream s) throws java.io.IOException {
        if (!s.markSupported()) return;
        //-RAC@ assume s.isOpen;
        s.setLineNumber(3);
        s.mark(10);
        s.setLineNumber(8);
        s.reset();
        int n = s.getLineNumber();
        //@ check n == 3;
    }

    public static void others(LineNumberInputStream s) throws java.io.IOException {
        //-RAC@ assume s.isOpen;
        int a = s.available();
        long k = s.skip(1);
        byte[] x = new byte[3];
        int n = s.read(x, 0, 2);
        //@ check a >= 0 & -1 <= n <= 2;
    }

    public static void wrong_secondLine() throws java.io.IOException {
        LineNumberInputStream s = new LineNumberInputStream(lines());
        int c = s.read(), n = s.getLineNumber();
        //@ check n == 1;
    }
}
