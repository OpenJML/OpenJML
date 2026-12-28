import java.io.*;

public class TestBufferedReader {

    public static int[] open() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        //-RAC@ check s.isOpen;
        int a = s.read();
        //@ check -1 <= a <= 65535;
        int b = s.read(new char[2], 0, 2);
        //@ check -1 <= b <= 2;
        //-RAC@ check s.isOpen;
        s.close();
        //-RAC@ check !s.isOpen;
        return new int[]{ a, b };
    }

    public static void wrong_openRead() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        int a = s.read();
        //@ check a < 0;
    }

    public static void wrong_openIsOpen() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        //-RAC@ check s.isOpen;
    }

    public static void badSize() throws IOException {
        boolean thrown = false;
        try { new BufferedReader(new StringReader("abcd"), 0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closesUnderlying() throws IOException {
        StringReader in = new StringReader("abcd");
        BufferedReader s = new BufferedReader(in);
        s.close();
        boolean thrown = false;
        try { in.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closesUnderlying() throws IOException {
        StringReader in = new StringReader("abcd");
        BufferedReader s = new BufferedReader(in);
        s.close();
        boolean thrown = false;
        try { in.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static int lines() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("a"));
        int n = 0;
        if (s.readLine() != null) n++;
        if (s.readLine() != null) n++;
        return n;
    }

    public static void wrong_readLineNotNull() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader(""));
        var r = s.readLine();
        //@ check r != null;
    }

    public static void closed_read() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_read() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readArray() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readArray() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2]); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readRange() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readRange() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readBuffer(java.nio.CharBuffer cb) throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(cb); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readBuffer(java.nio.CharBuffer cb) throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(cb); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skip() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.skip(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skip() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.skip(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_ready() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.ready(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_ready() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.ready(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_mark() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.mark(5); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_mark() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.mark(5); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_reset() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_reset() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_transferTo() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.transferTo(new StringWriter()); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_transferTo() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.transferTo(new StringWriter()); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readEmptyArray() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(new char[0]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readEmptyArray_throws() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(new char[0]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readEmptyArray_works() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(new char[0]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readEmptyRange() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readEmptyRange_throws() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readEmptyRange_works() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skip0() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.skip(0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skip0_throws() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.skip(0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_skip0_works() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.skip(0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skipNegative() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.skip(-1); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skipNegative_throws() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.skip(-1); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_skipNegative_works() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.skip(-1); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readBadRange() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readBadRange() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_close() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_markNegative() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.mark(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_markNegative() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.mark(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_markSupported() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        var r = s.markSupported();
        //@ check r;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_markSupported() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        var r = s.markSupported();
        //@ check !(r);
    }

    public static void closed_readLine() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.readLine(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readLine() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.readLine(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_lines() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.lines(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_lines() throws IOException {
        BufferedReader s = new BufferedReader(new StringReader("abcd"));
        s.close();
        boolean thrown = false;
        try { s.lines(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void main(String... args) throws IOException {
        System.out.println(java.util.Arrays.toString(open()));
        wrong_openRead();
        wrong_openIsOpen();
        badSize();
        closesUnderlying();
        wrong_closesUnderlying();
        System.out.println(lines());
        wrong_readLineNotNull();
        closed_read();
        wrong_closed_read();
        closed_readArray();
        wrong_closed_readArray();
        closed_readRange();
        wrong_closed_readRange();
        closed_readBuffer(java.nio.CharBuffer.allocate(2));
        wrong_closed_readBuffer(java.nio.CharBuffer.allocate(2));
        closed_skip();
        wrong_closed_skip();
        closed_ready();
        wrong_closed_ready();
        closed_mark();
        wrong_closed_mark();
        closed_reset();
        wrong_closed_reset();
        closed_transferTo();
        wrong_closed_transferTo();
        closed_readEmptyArray();
        wrong_closed_readEmptyArray_throws();
        wrong_closed_readEmptyArray_works();
        closed_readEmptyRange();
        wrong_closed_readEmptyRange_throws();
        wrong_closed_readEmptyRange_works();
        closed_skip0();
        wrong_closed_skip0_throws();
        wrong_closed_skip0_works();
        closed_skipNegative();
        wrong_closed_skipNegative_throws();
        wrong_closed_skipNegative_works();
        closed_readBadRange();
        wrong_closed_readBadRange();
        closed_close();
        wrong_closed_close();
        closed_markNegative();
        wrong_closed_markNegative();
        closed_markSupported();
        wrong_closed_markSupported();
        closed_readLine();
        wrong_closed_readLine();
        closed_lines();
        wrong_closed_lines();
        System.out.println("END");
    }
}
