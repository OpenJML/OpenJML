import java.io.*;

// The specs of these java.io methods left no normal return, or gave a wrong value (#1349).
// Each method named wrong_... states something false, which must be reported; no other method has a warning.
public class Streams {
  static void wrong_fisRead(FileInputStream in) throws IOException { int n = in.read(new byte[3]); /*@ check n == 5; */ }
  static void wrong_fisRead3(FileInputStream in) throws IOException { int n = in.read(new byte[3], 0, 3); /*@ check n == 5; */ }
  //@ requires in.isOpen;
  static void wrong_fisReadAll(FileInputStream in) throws IOException { byte[] b = in.readAllBytes(); /*@ check b.length == 5; */ }

  //@ requires in.isOpen;
  static void close(InputStream in) throws IOException { in.close(); /*@ check !in.isOpen; */ }
  //@ requires in.isOpen;
  static void wrong_close(InputStream in) throws IOException { in.close(); /*@ check false; */ }
  //@ requires out.isOpen & !out.wasClosed;
  static void close(OutputStream out) throws IOException { out.close(); /*@ check !out.isOpen & out.wasClosed; */ }
  //@ requires out.isOpen & !out.wasClosed;
  static void wrong_close(OutputStream out) throws IOException { out.close(); /*@ check false; */ }

  static void wrong_fos(String s) throws IOException { new FileOutputStream(s); /*@ check false; */ }
  static void wrong_fosAppend(String s) throws IOException { new FileOutputStream(s, true); /*@ check false; */ }
  static void wrong_fosFile(File f) throws IOException { new FileOutputStream(f); /*@ check false; */ }
  static void wrong_fosFileAppend(File f) throws IOException { new FileOutputStream(f, true); /*@ check false; */ }
  static void wrong_fosFD(FileDescriptor f) { new FileOutputStream(f); /*@ check false; */ }
  static void wrong_fosNotFound(String s) { try { new FileOutputStream(s); } catch (FileNotFoundException e) { /*@ check false; */ } }
  static void wrong_fosClose(String s) throws IOException { var o = new FileOutputStream(s); o.write(3); o.close(); /*@ check false; */ }

  static void byte255() {
    int b = new ByteArrayInputStream(new byte[]{ -1 }).read();
    //@ check b == 255;
  }
  static void wrong_byte255() {
    int b = new ByteArrayInputStream(new byte[]{ -1 }).read();
    //@ check b == -1;
  }
  static void reset() {
    ByteArrayInputStream in = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
    in.read(); in.reset();
    int n = in.available();
    //@ check n == 3;
  }
  static void wrong_reset() {
    ByteArrayInputStream in = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
    in.read(); in.reset();
    int n = in.available();
    //@ check n == 2;
  }
}
