// Issue #1356: every assertion in a method named wrong... fails in Java, so each of those gets a warning; the others hold
public class TestJava {
  static void wrongRange() {
    boolean threw = false;
    try { new StringBuilder().append(new char[1], 0, 2); } catch (IndexOutOfBoundsException e) { threw = true; }
    assert !threw;
  }
  static void wrongNullArray() {
    boolean threw = false;
    try { new StringBuilder().append((char[]) null); } catch (NullPointerException e) { threw = true; }
    assert !threw;
  }
  static void wrongCodePoint() {
    boolean threw = false;
    try { new StringBuilder().appendCodePoint(0x110000); } catch (IllegalArgumentException e) { threw = true; }
    assert !threw;
  }
  static void wrongSequenceRange() {
    boolean threw = false;
    try { new StringBuilder().append("abc", 2, 9); } catch (IndexOutOfBoundsException e) { threw = true; }
    assert !threw;
  }
  static void wrongEnsureCapacity() {
    StringBuilder sb = new StringBuilder();
    sb.ensureCapacity(100);
    int c = sb.capacity();
    assert c == 16;
  }
  static void wrongAppendCapacity() {
    StringBuilder sb = new StringBuilder();
    sb.append("0123456789012345678901234567890123456789");
    int c = sb.capacity();
    assert c == 16;
  }
  static void wrongSelf() {
    StringBuilder sb = new StringBuilder("ab");
    sb.append(sb);
    int n = sb.length();
    assert n == 5;
  }
  static void wrongNegativeSize() {
    boolean threw = false;
    try { new StringBuffer(-1); } catch (NegativeArraySizeException e) { threw = true; }
    assert !threw;
  }
  static void reversePair() { // not provable when reverse() is specified one char at a time
    StringBuilder sb = new StringBuilder();
    sb.append('\uD83D'); sb.append('\uDE00');
    sb.reverse();
    char c = sb.charAt(0);
    assert c == '\uD83D';
  }
  static void bufferOfString() {
    StringBuffer sb = new StringBuffer("abc");
    int n = sb.length();
    assert n == 3;
  }
  static void appendNullString() {
    StringBuilder sb = new StringBuilder("ab");
    sb.append((String) null);
    int n = sb.length();
    assert n == 6;
  }
}
