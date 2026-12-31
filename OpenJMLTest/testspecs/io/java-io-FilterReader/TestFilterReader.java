import java.io.*;

public class TestFilterReader {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        open();
        wrong_open_1();
        wrong_open_2();
        wrong_open_3();
        wrong_open_4();
        wrong_open_5();
        mark();
        wrong_mark_1();
        wrong_mark_2();
        close();
        wrong_close_1();
        wrong_close_2();
        wrong_close_3();
        System.out.println("DONE");
    }

    static class Sub extends FilterReader {
        //@ public normal_behavior
        //-RAC@   ensures isOpen & this.in == in & throwsIfClosed == in.throwsIfClosed & _markSupported == in._markSupported;
        //@ pure
        public Sub(Reader in) { super(in); }
    }

    public static void open() throws IOException {
        FilterReader r = new Sub(new StringReader("abcd"));
        //-RAC@ check r.isOpen;
        int a = r.read();
        //@ check -1 <= a <= 65535;
        int n = r.read(new char[2], 0, 2);
        //@ check -1 <= n <= 2;
        long k = r.skip(1);
        //@ check 0 <= k <= 1;
        r.ready();
        //-RAC@ check r.isOpen;
    }

    public static void mark() throws IOException {
        FilterReader r = new Sub(new StringReader("abcd"));
        boolean s = r.markSupported();
        //@ check s;
        r.mark(5);
        r.reset();
        //-RAC@ check r.isOpen;
    }

    public static void close() throws IOException {
        Reader u = new StringReader("abcd");
        FilterReader r = new Sub(u);
        r.close();
        //-RAC@ check !r.isOpen;
        //-RAC@ check !u.isOpen;
        boolean thrown = false;
        try { r.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_open_1() throws IOException {
        FilterReader r = new Sub(new StringReader("abcd"));
        //-RAC@ check !r.isOpen;
    }

    public static void wrong_open_2() throws IOException {
        FilterReader r = new Sub(new StringReader("abcd"));
        int a = r.read();
        //@ check !(-1 <= a <= 65535);
    }

    public static void wrong_open_3() throws IOException {
        FilterReader r = new Sub(new StringReader("abcd"));
        int a = r.read();
        int n = r.read(new char[2], 0, 2);
        //@ check !(-1 <= n <= 2);
    }

    public static void wrong_open_4() throws IOException {
        FilterReader r = new Sub(new StringReader("abcd"));
        int a = r.read();
        int n = r.read(new char[2], 0, 2);
        long k = r.skip(1);
        //@ check !(0 <= k <= 1);
    }

    public static void wrong_open_5() throws IOException {
        FilterReader r = new Sub(new StringReader("abcd"));
        int a = r.read();
        int n = r.read(new char[2], 0, 2);
        long k = r.skip(1);
        r.ready();
        //-RAC@ check !r.isOpen;
    }

    public static void wrong_mark_1() throws IOException {
        FilterReader r = new Sub(new StringReader("abcd"));
        boolean s = r.markSupported();
        //@ check !s;
    }

    public static void wrong_mark_2() throws IOException {
        FilterReader r = new Sub(new StringReader("abcd"));
        boolean s = r.markSupported();
        r.mark(5);
        r.reset();
        //-RAC@ check !r.isOpen;
    }

    public static void wrong_close_1() throws IOException {
        Reader u = new StringReader("abcd");
        FilterReader r = new Sub(u);
        r.close();
        //-RAC@ check r.isOpen;
    }

    public static void wrong_close_2() throws IOException {
        Reader u = new StringReader("abcd");
        FilterReader r = new Sub(u);
        r.close();
        //-RAC@ check u.isOpen;
    }

    public static void wrong_close_3() throws IOException {
        Reader u = new StringReader("abcd");
        FilterReader r = new Sub(u);
        r.close();
        boolean thrown = false;
        try { r.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }
}
