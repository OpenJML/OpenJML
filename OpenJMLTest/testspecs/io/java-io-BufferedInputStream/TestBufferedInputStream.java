import java.io.*;

public class TestBufferedInputStream {

    public static int[] open(File f) throws IOException {
        BufferedInputStream s = new BufferedInputStream(new FileInputStream(f), 10);
        //-RAC@ check s.isOpen;
        int b = s.read();
        //@ check -1 <= b <= 255;
        int n = s.read(new byte[2], 0, 2);
        //@ check -1 <= n <= 2;
        s.close();
        //-RAC@ check !s.isOpen;
        return new int[]{ b, n };
    }

    public static void badSize() throws IOException {
        boolean thrown = false;
        try { new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }), 0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closesUnderlying(File f) throws IOException {
        FileInputStream in = new FileInputStream(f);
        BufferedInputStream s = new BufferedInputStream(in);
        s.close();
        //-RAC@ check !in.isOpen;
        boolean thrown = false;
        try { in.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_underlying(File f) throws IOException {
        FileInputStream in = new FileInputStream(f);
        BufferedInputStream s = new BufferedInputStream(in);
        s.close();
        boolean thrown = false;
        try { in.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_read() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_read() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readArray() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readArray() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2]); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readRange() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readRange() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readAll() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readAllBytes(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readAll() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readAllBytes(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readN() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readNBytes(2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readN() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readNBytes(2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readNRange() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readNRange() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skip() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skip(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skip() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skip(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skip0() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skip(0); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skip0() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skip(0); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skipN() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skipN() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_available() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.available(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_available() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.available(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_reset() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_reset() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_transferTo() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.transferTo(new ByteArrayOutputStream()); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_transferTo() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.transferTo(new ByteArrayOutputStream()); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readEmptyArray() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new byte[0]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readEmptyArray_throws() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new byte[0]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readEmptyArray_works() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new byte[0]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readEmptyRange() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readEmptyRange_throws() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readEmptyRange_works() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readN0() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readNBytes(0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readN0_throws() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readNBytes(0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readN0_works() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readNBytes(0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readNEmptyRange() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readNEmptyRange_throws() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readNEmptyRange_works() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skipN0() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skipN0_throws() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_skipN0_works() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readBadRange() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readBadRange() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readNNegative() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readNBytes(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readNNegative() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readNBytes(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readNBadRange() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readNBadRange() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_mark() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.mark(5); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_mark() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.mark(5); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_close() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_markSupported() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        var r = s.markSupported();
        //@ check r;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_markSupported() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        var r = s.markSupported();
        //@ check !(r);
    }

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestBufferedInputStream", null);
        f.deleteOnExit();
        try (FileOutputStream w = new FileOutputStream(f)) { w.write(200); w.write(1); w.write(2); }
        System.out.println(java.util.Arrays.toString(open(f)));
        badSize();
        closesUnderlying(f);
        wrong_underlying(f);
        closed_read();
        wrong_closed_read();
        closed_readArray();
        wrong_closed_readArray();
        closed_readRange();
        wrong_closed_readRange();
        closed_readAll();
        wrong_closed_readAll();
        closed_readN();
        wrong_closed_readN();
        closed_readNRange();
        wrong_closed_readNRange();
        closed_skip();
        wrong_closed_skip();
        closed_skip0();
        wrong_closed_skip0();
        closed_skipN();
        wrong_closed_skipN();
        closed_available();
        wrong_closed_available();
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
        closed_readN0();
        wrong_closed_readN0_throws();
        wrong_closed_readN0_works();
        closed_readNEmptyRange();
        wrong_closed_readNEmptyRange_throws();
        wrong_closed_readNEmptyRange_works();
        closed_skipN0();
        wrong_closed_skipN0_throws();
        wrong_closed_skipN0_works();
        closed_readBadRange();
        wrong_closed_readBadRange();
        closed_readNNegative();
        wrong_closed_readNNegative();
        closed_readNBadRange();
        wrong_closed_readNBadRange();
        closed_mark();
        wrong_closed_mark();
        closed_close();
        wrong_closed_close();
        closed_markSupported();
        wrong_closed_markSupported();
        System.out.println("END");
    }
}
