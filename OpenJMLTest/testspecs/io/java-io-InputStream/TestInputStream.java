import java.io.*;
public class TestInputStream {

  public static void main(String ... args) {
    try {
        t1();
        wrong_t1();
        closed_read();
        closed_readArray();
        closed_readAll();
        closed_readN();
        closed_skip();
        closed_available();
        closed_reset();
        wrong_closed();
        negativeLength();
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

  public static void closed_read() throws IOException {
      var st = InputStream.nullInputStream();
      st.close();
      boolean thrown = false;
      try { st.read(); } catch (IOException e) { thrown = true; }
      //@ check thrown;
  }

  public static void closed_readArray() throws IOException {
      var st = InputStream.nullInputStream();
      st.close();
      boolean thrown = false;
      try { st.read(new byte[2]); } catch (IOException e) { thrown = true; }
      //@ check thrown;
  }

  public static void closed_readAll() throws IOException {
      var st = InputStream.nullInputStream();
      st.close();
      boolean thrown = false;
      try { st.readAllBytes(); } catch (IOException e) { thrown = true; }
      //@ check thrown;
  }

  public static void closed_readN() throws IOException {
      var st = InputStream.nullInputStream();
      st.close();
      boolean thrown = false;
      try { st.readNBytes(2); } catch (IOException e) { thrown = true; }
      //@ check thrown;
  }

  public static void closed_skip() throws IOException {
      var st = InputStream.nullInputStream();
      st.close();
      boolean thrown = false;
      try { st.skip(1); } catch (IOException e) { thrown = true; }
      //@ check thrown;
  }

  public static void closed_available() throws IOException {
      var st = InputStream.nullInputStream();
      st.close();
      boolean thrown = false;
      try { st.available(); } catch (IOException e) { thrown = true; }
      //@ check thrown;
  }

  public static void closed_reset() throws IOException {
      var st = InputStream.nullInputStream();
      st.close();
      boolean thrown = false;
      try { st.reset(); } catch (IOException e) { thrown = true; }
      //@ check thrown;
  }

  public static void wrong_closed() throws IOException {
      var st = InputStream.nullInputStream();
      st.close();
      boolean thrown = false;
      try { st.read(); } catch (IOException e) { thrown = true; }
      //@ check !thrown;
  }

  public static void negativeLength() throws IOException {
      var st = InputStream.nullInputStream();
      boolean thrown = false;
      try { st.readNBytes(-1); } catch (IllegalArgumentException e) { thrown = true; }
      //@ check thrown;
  }
}
