import java.io.*;
public class TestInputStream {

  public static void main(String ... args) {
    try {
        t1();
        wrong_t1();
        negativeLength();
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
        constructed();
        nullArguments();
        nullArgumentN();
    } catch (Exception e) {
        System.out.println("Unexpected exception: " + e);
    }
  }

  public static void t1() throws IOException {
      var st = InputStream.nullInputStream();
      var k = st.read();
      //@ check k == -1;
  }

  public static void wrong_t1() throws IOException {
      var st = InputStream.nullInputStream();
      var k = st.read();
      //@ check k != -1;
  }

  public static void negativeLength() throws IOException {
      var st = InputStream.nullInputStream();
      boolean thrown = false;
      try { st.readNBytes(-1); } catch (IllegalArgumentException e) { thrown = true; }
      //@ check thrown;
  }

    public static void closed_read() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_read() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readArray() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readArray() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2]); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readRange() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readRange() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readAll() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readAllBytes(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readAll() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readAllBytes(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readN() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readNBytes(2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readN() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readNBytes(2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readNRange() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readNRange() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skip() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.skip(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skip() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.skip(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skip0() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.skip(0); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skip0() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.skip(0); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skipN() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skipN() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_available() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.available(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_available() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.available(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_reset() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_reset() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_transferTo() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.transferTo(new ByteArrayOutputStream()); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_transferTo() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.transferTo(new ByteArrayOutputStream()); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readEmptyArray() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.read(new byte[0]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readEmptyArray_throws() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.read(new byte[0]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readEmptyArray_works() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.read(new byte[0]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readEmptyRange() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readEmptyRange_throws() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readEmptyRange_works() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readN0() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readNBytes(0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readN0_throws() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readNBytes(0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readN0_works() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readNBytes(0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readNEmptyRange() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readNEmptyRange_throws() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readNEmptyRange_works() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skipN0() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skipN0_throws() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_skipN0_works() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readBadRange() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readBadRange() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readNNegative() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readNBytes(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readNNegative() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readNBytes(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readNBadRange() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readNBadRange() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_mark() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.mark(5); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_mark() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.mark(5); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_close() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_markSupported() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        var r = s.markSupported();
        //@ check !r;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_markSupported() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        var r = s.markSupported();
        //@ check !(!r);
    }

    static class Empty extends InputStream {
        //-RAC@ public normal_behavior
        //-RAC@   ensures isOpen & !_markSupported;
        //@ pure
        public Empty() { super(); }
        // inherits specs
        @org.jmlspecs.annotation.SkipEsc
        public int read() { return -1; }
    }

    public static void constructed() throws IOException {
        Empty s = new Empty();
        //-RAC@ check s.isOpen;
        int i = s.read();
        //@ check -1 <= i <= 255;
        boolean m = s.markSupported();
        //@ check !m;
    }

    public static void nullArguments() throws IOException {
        InputStream s = InputStream.nullInputStream();
        boolean t0 = false, t1 = false;
        try { int i = s.read(null); } catch (NullPointerException e) { t0 = true; }
        try { long l = s.transferTo(null); } catch (NullPointerException e) { t1 = true; }
        //@ check t0 & t1;
    }

    public static void nullArgumentN() throws IOException {
        InputStream s = InputStream.nullInputStream();
        boolean t = false;
        try { int i = s.readNBytes(null, 0, 0); } catch (NullPointerException e) { t = true; }
        //@ check t;
    }
}
