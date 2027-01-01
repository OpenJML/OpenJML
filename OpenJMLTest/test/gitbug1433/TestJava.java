// Library methods whose specs omitted exceptions or null results, or were contradictory (#1433).
// Mac.clone() is not included: the specs it inherits from Object.clone() still exclude an exception.
// Except in the methods named valid..., every assertion can fail in Java, so each method must have a warning.
import java.security.*;
import java.security.spec.*;
import javax.crypto.*;
import java.nio.channels.SocketChannel;
import java.util.concurrent.CountDownLatch;

public class TestJava {
  static void parameters() {
    boolean threw = false;
    try { AlgorithmParameters.getInstance("NOPE"); } catch (NoSuchAlgorithmException e) { threw = true; }
    assert !threw;
  }
  static void generator() {
    boolean threw = false;
    try { AlgorithmParameterGenerator.getInstance("NOPE"); } catch (NoSuchAlgorithmException e) { threw = true; }
    assert !threw;
  }
  static void generatorInit(AlgorithmParameterGenerator g) {
    boolean threw = false;
    try { g.init(7); } catch (InvalidParameterException e) { threw = true; }
    assert !threw;
  }
  static void cipher() {
    boolean threw = false;
    try { Cipher.getInstance("NOPE"); } catch (GeneralSecurityException e) { threw = true; }
    assert !threw;
  }
  static void cipherProvider() throws NoSuchAlgorithmException, NoSuchPaddingException {
    boolean threw = false;
    try { Cipher.getInstance("AES", "NOPE"); } catch (NoSuchProviderException e) { threw = true; }
    assert !threw;
  }
  static void cipherInitParameters(Cipher c, Key k, AlgorithmParameterSpec s) throws InvalidKeyException {
    boolean threw = false;
    try { c.init(Cipher.ENCRYPT_MODE, k, s); } catch (InvalidAlgorithmParameterException e) { threw = true; }
    assert !threw;
  }
  static void cipherInitMode(Cipher c, Key k) throws InvalidKeyException {
    boolean threw = false;
    try { c.init(99, k); } catch (InvalidParameterException e) { threw = true; }
    assert !threw;
  }
  static void doFinal(Cipher c, byte[] b) {
    boolean threw = false;
    try { c.doFinal(b); } catch (GeneralSecurityException e) { threw = true; } //@ allow IllegalStateException;
    assert !threw;
  }
  static void doFinalLength(Cipher c, byte[] b) throws GeneralSecurityException {
    byte[] r = c.doFinal(b); //@ allow IllegalStateException;
    assert r.length == b.length;
  }
  static void doFinalOutput(Cipher c, byte[] b, byte[] out) {
    boolean threw = false;
    try { c.doFinal(b, 0, b.length, out, 0); } catch (GeneralSecurityException e) { threw = true; } //@ allow IllegalStateException;
    assert !threw;
  }
  static void updateAAD(Cipher c, byte[] b) {
    boolean threw = false;
    try { c.updateAAD(b); } catch (IllegalStateException e) { threw = true; }
    assert !threw;
  }
  // The specs of the next four calls were contradictory
  //@ requires c.isInitialized && c.mode == Cipher.ENCRYPT_MODE;
  static void updateEmpty(Cipher c) {
    c.update(new byte[0]);
    assert false;
  }
  //@ requires !c.isInitialized;
  static void updateRange3(Cipher c, byte[] b) {
    try { c.update(b, -1, 5); } catch (IllegalStateException e) { }
    assert false;
  }
  //@ requires !c.isInitialized;
  static void updateRange4(Cipher c, byte[] b, byte[] out) throws ShortBufferException {
    try { c.update(b, -1, 5, out); } catch (IllegalStateException e) { }
    assert false;
  }
  //@ requires !c.isInitialized;
  static void updateRange5(Cipher c, byte[] b, byte[] out) throws ShortBufferException {
    try { c.update(b, -1, 5, out, 0); } catch (IllegalStateException e) { }
    assert false;
  }
  //@ requires c.isInitialized && c.mode == Cipher.ENCRYPT_MODE;
  static void updateRangeInitialized(Cipher c, byte[] b) {
    boolean threw = false;
    try { c.update(b, -1, 5); } catch (IllegalArgumentException e) { threw = true; }
    assert !threw;
  }
  static void validUninitialized(byte[] b) throws GeneralSecurityException {
    Cipher c = Cipher.getInstance("AES");
    boolean threw = false;
    try { c.update(b); } catch (IllegalStateException e) { threw = true; }
    assert threw;
  }
  static void validMode(Cipher c, Key k) throws GeneralSecurityException {
    boolean threw = false;
    try { c.init(0, k); } catch (InvalidParameterException e) { threw = true; }
    assert threw;
  }
  static void generatePublic(KeyFactory f, KeySpec s) {
    boolean threw = false;
    try { f.generatePublic(s); } catch (InvalidKeySpecException e) { threw = true; }
    assert !threw;
  }
  static void keyFactoryDH() throws NoSuchAlgorithmException {
    Object f = KeyFactory.getInstance("DH");
    assert f instanceof javax.crypto.interfaces.DHPublicKey;
  }
  static void agreementInit(KeyAgreement a, Key k) {
    boolean threw = false;
    try { a.init(k); } catch (InvalidKeyException e) { threw = true; }
    assert !threw;
  }
  static void doPhase(KeyAgreement a, Key k) throws InvalidKeyException {
    boolean threw = false;
    try { a.doPhase(k, true); } catch (IllegalStateException e) { threw = true; }
    assert !threw;
  }
  static void doPhaseNull(KeyAgreement a, Key k) throws InvalidKeyException {
    /*@ nullable */ Key r = a.doPhase(k, true);
    assert r != null;
  }
  static void generateSecret(KeyAgreement a) {
    boolean threw = false;
    try { a.generateSecret(); } catch (IllegalStateException e) { threw = true; }
    assert !threw;
  }
  static void macProvider() throws NoSuchAlgorithmException {
    boolean threw = false;
    try { Mac.getInstance("HmacSHA256", "NOPE"); } catch (NoSuchProviderException e) { threw = true; }
    assert !threw;
  }
  static void macInit(Mac m, Key k) {
    boolean threw = false;
    try { m.init(k); } catch (InvalidKeyException e) { threw = true; }
    assert !threw;
  }
  static void macInitParameters(Mac m, Key k, AlgorithmParameterSpec s) throws InvalidKeyException {
    boolean threw = false;
    try { m.init(k, s); } catch (InvalidAlgorithmParameterException e) { threw = true; }
    assert !threw;
  }
  static void await(CountDownLatch latch) {
    boolean threw = false;
    try { latch.await(); } catch (InterruptedException e) { threw = true; }
    assert !threw;
  }
  static void configureBlocking(SocketChannel c) {
    boolean threw = false;
    try { c.configureBlocking(false); } catch (java.io.IOException e) { threw = true; }
    assert !threw;
  }
}
