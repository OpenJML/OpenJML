// Every assertion fails in Java, so each method must have a warning (#1358).
// The case of List.toArray(T[]) in the issue is not included: its ArrayStoreException is not yet specified.
import java.io.*;
import java.nio.file.*;
import java.security.*;
import java.util.*;

public class TestJava {
  static void readAllBytes() {
    boolean threw = false;
    try { Files.readAllBytes(Paths.get("missing")); } catch (IOException e) { threw = true; }
    assert !threw;
  }
  static void setPosixFilePermissions() {
    boolean threw = false;
    try { Files.setPosixFilePermissions(Paths.get("missing"), new HashSet<>()); } catch (IOException e) { threw = true; }
    assert !threw;
  }
  static void messageDigest() {
    boolean threw = false;
    try { MessageDigest.getInstance("NOPE"); } catch (NoSuchAlgorithmException e) { threw = true; }
    assert !threw;
  }
  static void scannerNextFloat() {
    boolean threw = false;
    try { new Scanner(new ByteArrayInputStream(new byte[0])).nextFloat(); } catch (NoSuchElementException e) { threw = true; }
    assert !threw;
  }
  static void readerRead() throws IOException {
    boolean threw = false;
    Reader r = new StringReader("abc");
    try { r.read(new char[2], 5, 1); } catch (IndexOutOfBoundsException e) { threw = true; }
    assert !threw;
  }
  static void hashtableNullKey() {
    boolean threw = false;
    try { new Hashtable<String,Integer>().get(null); } catch (NullPointerException e) { threw = true; }
    assert !threw;
  }
  static void bitSet() {
    boolean threw = false;
    try { new BitSet(-1); } catch (NegativeArraySizeException e) { threw = true; }
    assert !threw;
  }
  static void nextGaussian() {
    boolean threw = false;
    try { new Random().nextGaussian(0.0, -1.0); } catch (IllegalArgumentException e) { threw = true; }
    assert !threw;
  }
  static void nextDoubleEmptyRange() {
    boolean threw = false;
    try { new Random().nextDouble(5.0, 3.0); } catch (IllegalArgumentException e) { threw = true; }
    assert !threw;
  }
  static void nextDoubleNegative() {
    double d = new Random().nextDouble(-5.0, 0.5);
    assert d >= 0;
  }
  static void control() {
    boolean threw = false;
    try { KeyPairGenerator.getInstance("NOPE"); } catch (NoSuchAlgorithmException e) { threw = true; }
    assert !threw;
  }
}
