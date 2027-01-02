// The mode of a Cipher is specified, so an operation that the mode does not allow is reported (#1566).
// The methods named valid... have no warnings; each of the others has one.
import java.security.*;
import java.util.concurrent.CountDownLatch;
import javax.crypto.*;

public class TestJava {
    static void validEncrypt(Cipher c, Key k, byte[] b) throws GeneralSecurityException {
        c.init(Cipher.ENCRYPT_MODE, k);
        c.update(b);
        c.doFinal();
    }

    static void validWrap(Cipher c, Key k) throws GeneralSecurityException {
        c.init(Cipher.WRAP_MODE, k);
        c.wrap(k);
    }

    //@ requires c.isInitialized && c.mode == Cipher.DECRYPT_MODE;
    static void validGiven(Cipher c, byte[] b) throws GeneralSecurityException {
        c.doFinal(b);
    }

    static void updateWrapMode(Cipher c, Key k, byte[] b) throws GeneralSecurityException {
        c.init(Cipher.WRAP_MODE, k);
        c.update(b);
    }

    static void unwrapWrapMode(Cipher c, Key k, byte[] b) throws GeneralSecurityException {
        c.init(Cipher.WRAP_MODE, k);
        c.unwrap(b, "AES", Cipher.SECRET_KEY);
    }

    //@ requires c.isInitialized;
    static void updateUnknownMode(Cipher c, byte[] b) {
        c.update(b);
    }

    static void wrapUnknownMode(Cipher c, Key k) throws GeneralSecurityException {
        c.wrap(k);
    }

    static void validLatch(CountDownLatch c) throws InterruptedException {
        long n = c.getCount();
        c.countDown();
        long m = c.getCount();
        //@ assert n > 0 ==> m == n - 1;
        c.await();
        long z = c.getCount();
        //@ assert z == 0;
    }

    static void provider() {
        Provider p = Security.getProvider("NOPE"); // null if there is no such provider
    }
}
