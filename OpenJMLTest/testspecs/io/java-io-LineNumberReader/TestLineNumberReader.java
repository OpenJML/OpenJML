import java.io.*;

public class TestLineNumberReader {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        start();
        wrong_start_1();
        wrong_start_2();
        set(7);
        wrong_set(7);
        readLine();
        wrong_readLine();
        read();
        wrong_read_1();
        wrong_read_2();
        wrong_read_3();
        markReset();
        wrong_markReset();
        skip();
        wrong_skip_1();
        wrong_skip_2();
        wrong_skip_3();
        badSize();
        wrong_badSize();
        closed();
        wrong_closed_1();
        wrong_closed_2();
        getSetLineNumber(new LineNumberReader(new StringReader("a")), 1, 2);
        System.out.println("DONE");
    }

    public static void start() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("a\nb"));
        //@ check r.getLineNumber() == 0;
        LineNumberReader q = new LineNumberReader(new StringReader("a\nb"), 10);
        //@ check q.getLineNumber() == 0;
    }

    public static void set(int n) throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("a\nb"));
        r.setLineNumber(n);
        //@ check r.getLineNumber() == n;
    }

    public static void readLine() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("a\nb"));
        /*@ nullable */ String s = r.readLine();
        int n = s == null ? 1 : r.getLineNumber();
        //@ check n == 1;
    }

    public static void read() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("\r\nb"));
        int c = r.read();
        //@ check c != '\r';
        int n = c == '\n' ? r.getLineNumber() : 1;
        //@ check n == 1;
        //@ check r.getLineNumber() <= 1;
    }

    public static void markReset() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("a\nb\nc"));
        r.setLineNumber(10);
        r.mark(5);
        r.readLine();
        r.reset();
        //@ check r.getLineNumber() == 10;
    }

    public static void skip() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("a\nb\nc"));
        long k = r.skip(3);
        //@ check 0 <= k <= 3;
        int m = r.read(new char[4], 0, 4);
        //@ check -1 <= m <= 4;
        boolean thrown = false;
        try { r.skip(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badSize() throws IOException {
        boolean thrown = false;
        try { new LineNumberReader(new StringReader("a"), 0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("a\nb"));
        r.close();
        //-RAC@ check !r.isOpen;
        boolean thrown = false;
        try { r.readLine(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_start_1() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("a\nb"));
        //@ check r.getLineNumber() != 0;
    }

    public static void wrong_start_2() throws IOException {
        LineNumberReader q = new LineNumberReader(new StringReader("a\nb"), 10);
        //@ check q.getLineNumber() != 0;
    }

    public static void wrong_set(int n) throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("a\nb"));
        r.setLineNumber(n);
        //@ check r.getLineNumber() != n;
    }

    public static void wrong_readLine() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("a\nb"));
        /*@ nullable */ String s = r.readLine();
        int n = s == null ? 1 : r.getLineNumber();
        //@ check n != 1;
    }

    public static void wrong_read_1() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("\r\nb"));
        int c = r.read();
        //@ check !(c != '\r');
    }

    public static void wrong_read_2() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("\r\nb"));
        int c = r.read();
        int n = c == '\n' ? r.getLineNumber() : 1;
        //@ check n != 1;
    }

    public static void wrong_read_3() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("\r\nb"));
        int c = r.read();
        int n = c == '\n' ? r.getLineNumber() : 1;
        //@ check !(r.getLineNumber() <= 1);
    }

    public static void wrong_markReset() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("a\nb\nc"));
        r.setLineNumber(10);
        r.mark(5);
        r.readLine();
        r.reset();
        //@ check r.getLineNumber() != 10;
    }

    public static void wrong_skip_1() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("a\nb\nc"));
        long k = r.skip(3);
        //@ check !(0 <= k <= 3);
    }

    public static void wrong_skip_2() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("a\nb\nc"));
        long k = r.skip(3);
        int m = r.read(new char[4], 0, 4);
        //@ check !(-1 <= m <= 4);
    }

    public static void wrong_skip_3() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("a\nb\nc"));
        long k = r.skip(3);
        int m = r.read(new char[4], 0, 4);
        boolean thrown = false;
        try { r.skip(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badSize() throws IOException {
        boolean thrown = false;
        try { new LineNumberReader(new StringReader("a"), 0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_closed_1() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("a\nb"));
        r.close();
        //-RAC@ check r.isOpen;
    }

    public static void wrong_closed_2() throws IOException {
        LineNumberReader r = new LineNumberReader(new StringReader("a\nb"));
        r.close();
        boolean thrown = false;
        try { r.readLine(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void getSetLineNumber(LineNumberReader x, int a, int b) throws IOException {
        int p = x.getLineNumber();
        x.setLineNumber(a);
        int q = x.getLineNumber();
        x.setLineNumber(b);
        int r = x.getLineNumber();
        x.setLineNumber(q);
        int s = x.getLineNumber();
        //@ check q == a & r == b & s == a;
    }
}
