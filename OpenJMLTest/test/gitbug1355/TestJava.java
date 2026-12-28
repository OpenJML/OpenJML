// Issue #1355: the assertions of the methods named wrong_... fail in Java, so each of them gets a warning;
// all the other methods are legal and get none
import java.nio.*;

public class TestJava {
  static void wrong_positionBelowMark() {
    ByteBuffer b = ByteBuffer.allocate(10);
    b.position(3); b.mark(); b.position(1);
    assert false;
  }
  static void wrong_resetWithoutMark() {
    boolean threw = false;
    try { ByteBuffer.allocate(4).reset(); } catch (InvalidMarkException e) { threw = true; }
    assert !threw;
  }
  static void wrong_indexedGet() {
    boolean threw = false;
    try { ByteBuffer.allocate(4).getShort(3); } catch (IndexOutOfBoundsException e) { threw = true; }
    assert !threw;
  }
  static void wrong_sliceOfSlice() {
    ByteBuffer b = ByteBuffer.wrap(new byte[10]); b.position(2);
    ByteBuffer s = b.slice(); s.position(1);
    int offset = s.slice().arrayOffset();
    assert offset == 1;
  }
  static void wrong_control() {
    ByteBuffer b = ByteBuffer.allocate(10);
    b.position(3); b.mark(); b.position(4);
    assert false;
  }

  static void limitBelowPosition() { ByteBuffer b = ByteBuffer.allocate(10); b.position(5); b.limit(2); }
  static void getOwnArray()        { byte[] a = new byte[4]; ByteBuffer.wrap(a).get(a); }
  static void putOwnArray()        { byte[] a = new byte[4]; ByteBuffer.wrap(a).put(a); }
  static void putDuplicate()       { ByteBuffer b = ByteBuffer.allocate(4); b.put(b.duplicate()); }
  static void control()            { ByteBuffer.allocate(4).get(new byte[4]); }
}
