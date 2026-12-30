import java.util.concurrent.atomic.AtomicBoolean;

// Tests of the access modes (plain, opaque, acquire, release) and of the weak and exchanging forms of compareAndSet
public class TestAtomicBooleanModes {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        getSetPlain();
        getSetOpaque();
        getSetAcquire();
        exchange();
        exchangeAcquireRelease();
        exchangeSymbolic(true, true, false);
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
        AtomicBoolean a = new AtomicBoolean(true);
        boolean r = a.getPlain();
        //@ check r == true;
        a.setPlain(false);
        r = a.getPlain();
        //@ check r == false && a.get() == false;
    }

    public static void getSetOpaque() {
        AtomicBoolean a = new AtomicBoolean(true);
        boolean r = a.getOpaque();
        //@ check r == true;
        a.setOpaque(false);
        r = a.getOpaque();
        //@ check r == false && a.get() == false;
    }

    public static void getSetAcquire() {
        AtomicBoolean a = new AtomicBoolean(true);
        boolean r = a.getAcquire();
        //@ check r == true;
        a.setRelease(false);
        r = a.getAcquire();
        //@ check r == false && a.get() == false;
    }

    public static void exchange() {
        AtomicBoolean a = new AtomicBoolean(true);
        boolean r = a.compareAndExchange(true, false);
        //@ check r == true && a.get() == false;
        r = a.compareAndExchange(true, true);
        //@ check r == false && a.get() == false;
    }

    public static void exchangeAcquireRelease() {
        AtomicBoolean a = new AtomicBoolean(true);
        boolean r = a.compareAndExchangeAcquire(true, false);
        //@ check r == true && a.get() == false;
        r = a.compareAndExchangeRelease(false, true);
        //@ check r == false && a.get() == true;
    }

    public static void exchangeSymbolic(boolean v, boolean e, boolean n) {
        AtomicBoolean a = new AtomicBoolean(v);
        boolean r = a.compareAndExchange(e, n);
        //@ check r == v;
        //@ check a.get() == (r == e ? n : v);
    }

    public static void weakPlain() {
        AtomicBoolean a = new AtomicBoolean(true);
        boolean r = a.weakCompareAndSetPlain(true, false); // may fail for no reason
        //@ check a.get() == (r ? false : true);
        a.set(true);
        r = a.weakCompareAndSetPlain(false, true);
        //@ check !r && a.get() == true;
    }

    public static void weakVolatile() {
        AtomicBoolean a = new AtomicBoolean(true);
        boolean r = a.weakCompareAndSetVolatile(true, false); // may fail for no reason
        //@ check a.get() == (r ? false : true);
        a.set(true);
        r = a.weakCompareAndSetVolatile(false, true);
        //@ check !r && a.get() == true;
    }

    public static void weakAcquire() {
        AtomicBoolean a = new AtomicBoolean(true);
        boolean r = a.weakCompareAndSetAcquire(true, false); // may fail for no reason
        //@ check a.get() == (r ? false : true);
        a.set(true);
        r = a.weakCompareAndSetAcquire(false, true);
        //@ check !r && a.get() == true;
    }

    public static void weakRelease() {
        AtomicBoolean a = new AtomicBoolean(true);
        boolean r = a.weakCompareAndSetRelease(true, false); // may fail for no reason
        //@ check a.get() == (r ? false : true);
        a.set(true);
        r = a.weakCompareAndSetRelease(false, true);
        //@ check !r && a.get() == true;
    }

    public static void wrong_getPlain() {
        AtomicBoolean a = new AtomicBoolean(true);
        boolean r = a.getPlain();
        //@ check r == false;
    }

    public static void wrong_setRelease() {
        AtomicBoolean a = new AtomicBoolean(true);
        a.setRelease(false);
        //@ check a.get() == true;
    }

    public static void wrong_exchange() {
        AtomicBoolean a = new AtomicBoolean(true);
        boolean r = a.compareAndExchange(true, false);
        //@ check r == false; // the result is the old value
    }

    public static void wrong_exchangeFails() {
        AtomicBoolean a = new AtomicBoolean(true);
        a.compareAndExchange(false, false);
        //@ check a.get() == false;
    }

    public static void wrong_weak() {
        AtomicBoolean a = new AtomicBoolean(true);
        a.weakCompareAndSetPlain(true, false);
        //@ check a.get() == true;
    }
}
