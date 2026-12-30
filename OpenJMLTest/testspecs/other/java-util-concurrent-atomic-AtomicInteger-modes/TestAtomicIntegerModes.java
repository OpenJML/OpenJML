import java.util.concurrent.atomic.AtomicInteger;

// Tests of the access modes (plain, opaque, acquire, release) and of the weak and exchanging forms of compareAndSet
public class TestAtomicIntegerModes {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        getSetPlain();
        getSetOpaque();
        getSetAcquire();
        exchange();
        exchangeAcquireRelease();
        exchangeSymbolic(5, 5, 6);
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
        AtomicInteger a = new AtomicInteger(5);
        int r = a.getPlain();
        //@ check r == 5;
        a.setPlain(6);
        r = a.getPlain();
        //@ check r == 6 && a.get() == 6;
    }

    public static void getSetOpaque() {
        AtomicInteger a = new AtomicInteger(5);
        int r = a.getOpaque();
        //@ check r == 5;
        a.setOpaque(6);
        r = a.getOpaque();
        //@ check r == 6 && a.get() == 6;
    }

    public static void getSetAcquire() {
        AtomicInteger a = new AtomicInteger(5);
        int r = a.getAcquire();
        //@ check r == 5;
        a.setRelease(6);
        r = a.getAcquire();
        //@ check r == 6 && a.get() == 6;
    }

    public static void exchange() {
        AtomicInteger a = new AtomicInteger(5);
        int r = a.compareAndExchange(5, 6);
        //@ check r == 5 && a.get() == 6;
        r = a.compareAndExchange(5, 5);
        //@ check r == 6 && a.get() == 6;
    }

    public static void exchangeAcquireRelease() {
        AtomicInteger a = new AtomicInteger(5);
        int r = a.compareAndExchangeAcquire(5, 6);
        //@ check r == 5 && a.get() == 6;
        r = a.compareAndExchangeRelease(6, 5);
        //@ check r == 6 && a.get() == 5;
    }

    public static void exchangeSymbolic(int v, int e, int n) {
        AtomicInteger a = new AtomicInteger(v);
        int r = a.compareAndExchange(e, n);
        //@ check r == v;
        //@ check a.get() == (r == e ? n : v);
    }

    public static void weakPlain() {
        AtomicInteger a = new AtomicInteger(5);
        boolean r = a.weakCompareAndSetPlain(5, 6); // may fail for no reason
        //@ check a.get() == (r ? 6 : 5);
        a.set(5);
        r = a.weakCompareAndSetPlain(6, 5);
        //@ check !r && a.get() == 5;
    }

    public static void weakVolatile() {
        AtomicInteger a = new AtomicInteger(5);
        boolean r = a.weakCompareAndSetVolatile(5, 6); // may fail for no reason
        //@ check a.get() == (r ? 6 : 5);
        a.set(5);
        r = a.weakCompareAndSetVolatile(6, 5);
        //@ check !r && a.get() == 5;
    }

    public static void weakAcquire() {
        AtomicInteger a = new AtomicInteger(5);
        boolean r = a.weakCompareAndSetAcquire(5, 6); // may fail for no reason
        //@ check a.get() == (r ? 6 : 5);
        a.set(5);
        r = a.weakCompareAndSetAcquire(6, 5);
        //@ check !r && a.get() == 5;
    }

    public static void weakRelease() {
        AtomicInteger a = new AtomicInteger(5);
        boolean r = a.weakCompareAndSetRelease(5, 6); // may fail for no reason
        //@ check a.get() == (r ? 6 : 5);
        a.set(5);
        r = a.weakCompareAndSetRelease(6, 5);
        //@ check !r && a.get() == 5;
    }

    public static void wrong_getPlain() {
        AtomicInteger a = new AtomicInteger(5);
        int r = a.getPlain();
        //@ check r == 6;
    }

    public static void wrong_setRelease() {
        AtomicInteger a = new AtomicInteger(5);
        a.setRelease(6);
        //@ check a.get() == 5;
    }

    public static void wrong_exchange() {
        AtomicInteger a = new AtomicInteger(5);
        int r = a.compareAndExchange(5, 6);
        //@ check r == 6; // the result is the old value
    }

    public static void wrong_exchangeFails() {
        AtomicInteger a = new AtomicInteger(5);
        a.compareAndExchange(6, 6);
        //@ check a.get() == 6;
    }

    public static void wrong_weak() {
        AtomicInteger a = new AtomicInteger(5);
        a.weakCompareAndSetPlain(5, 6);
        //@ check a.get() == 5;
    }
}
