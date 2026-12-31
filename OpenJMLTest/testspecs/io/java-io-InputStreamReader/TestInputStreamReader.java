import java.io.*;

public class TestInputStreamReader {

    public static int[] open() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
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
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        int a = s.read();
        //@ check a < 0;
    }

    public static void wrong_openIsOpen() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        //-RAC@ check s.isOpen;
    }

    //-RAC@ requires in.isOpen;
    public static void closesUnderlying(FileInputStream in) throws IOException {
        InputStreamReader s = new InputStreamReader(in);
        s.close();
        boolean thrown = false;
        try { in.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    //-RAC@ requires in.isOpen;
    public static void wrong_closesUnderlying(FileInputStream in) throws IOException {
        InputStreamReader s = new InputStreamReader(in);
        s.close();
        boolean thrown = false;
        try { in.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_read() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_read() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readArray() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readArray() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2]); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readRange() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readRange() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readBuffer(java.nio.CharBuffer cb) throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(cb); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readBuffer(java.nio.CharBuffer cb) throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(cb); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skip() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skip(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skip() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skip(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_ready() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.ready(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_ready() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.ready(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_mark() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.mark(5); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_mark() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.mark(5); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_reset() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_reset() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_transferTo() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.transferTo(new StringWriter()); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_transferTo() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.transferTo(new StringWriter()); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readEmptyArray() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new char[0]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readEmptyArray_throws() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new char[0]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readEmptyArray_works() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new char[0]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readEmptyRange() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readEmptyRange_throws() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readEmptyRange_works() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skip0() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skip(0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skip0_throws() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skip(0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_skip0_works() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skip(0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skipNegative() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skip(-1); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skipNegative_throws() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skip(-1); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_skipNegative_works() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skip(-1); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readBadRange() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readBadRange() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_close() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_markNegative() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.mark(-1); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_markNegative() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.mark(-1); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_markSupported() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        var r = s.markSupported();
        //@ check !r;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_markSupported() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        var r = s.markSupported();
        //@ check !(!r);
    }

    public static void closed_getEncoding() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        /*@ nullable */ String r = s.getEncoding();
        //@ check r == null;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_getEncoding() throws IOException {
        InputStreamReader s = new InputStreamReader(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        /*@ nullable */ String r = s.getEncoding();
        //@ check !(r == null);
    }

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestInputStreamReader", null);
        f.deleteOnExit();
        try (FileOutputStream w = new FileOutputStream(f)) { w.write(65); w.write(66); }
        System.out.println(java.util.Arrays.toString(open()));
        wrong_openRead();
        wrong_openIsOpen();
        closesUnderlying(new FileInputStream(f));
        wrong_closesUnderlying(new FileInputStream(f));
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
        closed_getEncoding();
        wrong_closed_getEncoding();
        openCharsets(new ByteArrayInputStream(new byte[]{ 65 }), java.nio.charset.StandardCharsets.UTF_8);
        openDecoder(new ByteArrayInputStream(new byte[]{ 65 }), java.nio.charset.StandardCharsets.UTF_8.newDecoder());
        openName(new ByteArrayInputStream(new byte[]{ 65 }), "UTF-8");
        System.out.println("END");
    }

    public static void openCharsets(InputStream i, java.nio.charset.Charset c) throws IOException {
        InputStreamReader r = new InputStreamReader(i, c);
        //-RAC@ check r.isOpen & r.underlyingStream == i;
        boolean m = r.markSupported();
        //@ check !m;
    }

    public static void openDecoder(InputStream i, java.nio.charset.CharsetDecoder d) throws IOException {
        InputStreamReader r = new InputStreamReader(i, d);
        //-RAC@ check r.isOpen & r.underlyingStream == i;
        boolean m = r.markSupported();
        //@ check !m;
    }

    public static void openName(InputStream i, String n) throws IOException {
        InputStreamReader r = new InputStreamReader(i, n);
        //-RAC@ check r.isOpen & r.underlyingStream == i;
        boolean m = r.markSupported();
        //@ check !m;
    }
}
