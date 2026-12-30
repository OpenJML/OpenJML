import java.util.concurrent.atomic.AtomicLong;

// Tests of the access modes (plain, opaque, acquire, release) and of the weak and exchanging forms of compareAndSet
public class TestAtomicLongModes {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        getSetPlain();
        getSetOpaque();
        getSetAcquire();
        exchange();
        exchangeAcquireRelease();
        exchangeSymbolic(5L, 5L, 6L);
        weakPlain();
        weakVolatile();
        weakAcquire();
        weakRelease();
        wrong_getPlain();
        wrong_setRelease();
        wrong_exchange();
        wrong_exchangeFails();
        wrong_weak();
        System.out.println("DONE");
    }

    public static void getSetPlain() {
        AtomicLong a = new AtomicLong(5L);
        long r = a.getPlain();
        //@ check r == 5L;
        a.setPlain(6L);
        r = a.getPlain();
        //@ check r == 6L && a.get() == 6L;
    }

    public static void getSetOpaque() {
        AtomicLong a = new AtomicLong(5L);
        long r = a.getOpaque();
        //@ check r == 5L;
        a.setOpaque(6L);
        r = a.getOpaque();
        //@ check r == 6L && a.get() == 6L;
    }

    public static void getSetAcquire() {
        AtomicLong a = new AtomicLong(5L);
        long r = a.getAcquire();
        //@ check r == 5L;
        a.setRelease(6L);
        r = a.getAcquire();
        //@ check r == 6L && a.get() == 6L;
    }

    public static void exchange() {
        AtomicLong a = new AtomicLong(5L);
        long r = a.compareAndExchange(5L, 6L);
        //@ check r == 5L && a.get() == 6L;
        r = a.compareAndExchange(5L, 5L);
        //@ check r == 6L && a.get() == 6L;
    }

    public static void exchangeAcquireRelease() {
        AtomicLong a = new AtomicLong(5L);
        long r = a.compareAndExchangeAcquire(5L, 6L);
        //@ check r == 5L && a.get() == 6L;
        r = a.compareAndExchangeRelease(6L, 5L);
        //@ check r == 6L && a.get() == 5L;
    }

    public static void exchangeSymbolic(long v, long e, long n) {
        AtomicLong a = new AtomicLong(v);
        long r = a.compareAndExchange(e, n);
        //@ check r == v;
        //@ check a.get() == (r == e ? n : v);
    }

    public static void weakPlain() {
        AtomicLong a = new AtomicLong(5L);
        boolean r = a.weakCompareAndSetPlain(5L, 6L); // may fail for no reason
        //@ check a.get() == (r ? 6L : 5L);
        a.set(5L);
        r = a.weakCompareAndSetPlain(6L, 5L);
        //@ check !r && a.get() == 5L;
    }

    public static void weakVolatile() {
        AtomicLong a = new AtomicLong(5L);
        boolean r = a.weakCompareAndSetVolatile(5L, 6L); // may fail for no reason
        //@ check a.get() == (r ? 6L : 5L);
        a.set(5L);
        r = a.weakCompareAndSetVolatile(6L, 5L);
        //@ check !r && a.get() == 5L;
    }

    public static void weakAcquire() {
        AtomicLong a = new AtomicLong(5L);
        boolean r = a.weakCompareAndSetAcquire(5L, 6L); // may fail for no reason
        //@ check a.get() == (r ? 6L : 5L);
        a.set(5L);
        r = a.weakCompareAndSetAcquire(6L, 5L);
        //@ check !r && a.get() == 5L;
    }

    public static void weakRelease() {
        AtomicLong a = new AtomicLong(5L);
        boolean r = a.weakCompareAndSetRelease(5L, 6L); // may fail for no reason
        //@ check a.get() == (r ? 6L : 5L);
        a.set(5L);
        r = a.weakCompareAndSetRelease(6L, 5L);
        //@ check !r && a.get() == 5L;
    }

    public static void wrong_getPlain() {
        AtomicLong a = new AtomicLong(5L);
        long r = a.getPlain();
        //@ check r == 6L;
    }

    public static void wrong_setRelease() {
        AtomicLong a = new AtomicLong(5L);
        a.setRelease(6L);
        //@ check a.get() == 5L;
    }

    public static void wrong_exchange() {
        AtomicLong a = new AtomicLong(5L);
        long r = a.compareAndExchange(5L, 6L);
        //@ check r == 6L; // the result is the old value
    }

    public static void wrong_exchangeFails() {
        AtomicLong a = new AtomicLong(5L);
        a.compareAndExchange(6L, 6L);
        //@ check a.get() == 6L;
    }

    public static void wrong_weak() {
        AtomicLong a = new AtomicLong(5L);
        a.weakCompareAndSetPlain(5L, 6L);
        //@ check a.get() == 5L;
    }
}
