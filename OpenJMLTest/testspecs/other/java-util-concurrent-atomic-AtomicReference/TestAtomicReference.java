import java.util.concurrent.atomic.*;
import java.util.function.*;

public class TestAtomicReference {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct("v");
        separate(new AtomicReference<>("a"), new AtomicReference<>("b"));
        set();
        lazySet();
        setPlain();
        setOpaque();
        setRelease();
        getPlain();
        getOpaque();
        getAcquire();
        getAndSet();
        compareAndSet();
        compareAndExchange();
        compareAndExchangeAcquire();
        compareAndExchangeRelease();
        weakCompareAndSetPlain();
        weakCompareAndSetVolatile();
        weakCompareAndSetAcquire();
        weakCompareAndSetRelease();
        weakCompareAndSet();
        getAndUpdate();
        getAndUpdate_null();
        updateAndGet();
        updateAndGet_null();
        getAndAccumulate();
        getAndAccumulate_null();
        accumulateAndGet();
        accumulateAndGet_null();
        wrong_getAndUpdate();
        text();
        System.out.println("DONE");
    }

    public static void construct(Object v) {
        AtomicReference<Object> a = new AtomicReference<>(v);
        //@ check a.get() == v;
        AtomicReference<Object> b = new AtomicReference<>(null);
        //@ check b.get() == null;
        AtomicReference<Object> c = new AtomicReference<>();
        //@ check c.get() == null;
    }

    public static void separate(AtomicReference<Object> a, AtomicReference<Object> b) {
        //@ assume a != b;
        /*@ nullable */ Object old = b.get();
        a.set(null);
        //@ check a.get() == null && b.get() == old;
    }

    public static void set() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        a.set(Boolean.FALSE);
        //@ check a.get() == Boolean.FALSE;
        a.set(null);
        //@ check a.get() == null;
    }

    public static void lazySet() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        a.lazySet(Boolean.FALSE);
        //@ check a.get() == Boolean.FALSE;
        a.lazySet(null);
        //@ check a.get() == null;
    }

    public static void setPlain() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        a.setPlain(Boolean.FALSE);
        //@ check a.get() == Boolean.FALSE;
        a.setPlain(null);
        //@ check a.get() == null;
    }

    public static void setOpaque() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        a.setOpaque(Boolean.FALSE);
        //@ check a.get() == Boolean.FALSE;
        a.setOpaque(null);
        //@ check a.get() == null;
    }

    public static void setRelease() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        a.setRelease(Boolean.FALSE);
        //@ check a.get() == Boolean.FALSE;
        a.setRelease(null);
        //@ check a.get() == null;
    }

    public static void getPlain() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        /*@ nullable */ Object r = a.getPlain();
        //@ check r == Boolean.TRUE;
    }

    public static void getOpaque() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        /*@ nullable */ Object r = a.getOpaque();
        //@ check r == Boolean.TRUE;
    }

    public static void getAcquire() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        /*@ nullable */ Object r = a.getAcquire();
        //@ check r == Boolean.TRUE;
    }

    public static void getAndSet() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        /*@ nullable */ Object r = a.getAndSet(Boolean.FALSE);
        //@ check r == Boolean.TRUE && a.get() == Boolean.FALSE;
    }

    public static void compareAndSet() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        boolean r = a.compareAndSet(Boolean.TRUE, Boolean.FALSE);
        //@ check r && a.get() == Boolean.FALSE;
        r = a.compareAndSet(Boolean.TRUE, null);
        //@ check !r && a.get() == Boolean.FALSE;
    }

    public static void compareAndExchange() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        /*@ nullable */ Object r = a.compareAndExchange(Boolean.TRUE, Boolean.FALSE);
        //@ check r == Boolean.TRUE && a.get() == Boolean.FALSE;
        r = a.compareAndExchange(Boolean.TRUE, null);
        //@ check r == Boolean.FALSE && a.get() == Boolean.FALSE;
    }

    public static void compareAndExchangeAcquire() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        /*@ nullable */ Object r = a.compareAndExchangeAcquire(Boolean.TRUE, Boolean.FALSE);
        //@ check r == Boolean.TRUE && a.get() == Boolean.FALSE;
        r = a.compareAndExchangeAcquire(Boolean.TRUE, null);
        //@ check r == Boolean.FALSE && a.get() == Boolean.FALSE;
    }

    public static void compareAndExchangeRelease() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        /*@ nullable */ Object r = a.compareAndExchangeRelease(Boolean.TRUE, Boolean.FALSE);
        //@ check r == Boolean.TRUE && a.get() == Boolean.FALSE;
        r = a.compareAndExchangeRelease(Boolean.TRUE, null);
        //@ check r == Boolean.FALSE && a.get() == Boolean.FALSE;
    }

    public static void weakCompareAndSetPlain() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        boolean r = a.weakCompareAndSetPlain(Boolean.FALSE, null);
        //@ check !r && a.get() == Boolean.TRUE;
        r = a.weakCompareAndSetPlain(Boolean.TRUE, Boolean.FALSE);
        //@ check a.get() == (r ? Boolean.FALSE : Boolean.TRUE);
    }

    public static void weakCompareAndSetVolatile() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        boolean r = a.weakCompareAndSetVolatile(Boolean.FALSE, null);
        //@ check !r && a.get() == Boolean.TRUE;
        r = a.weakCompareAndSetVolatile(Boolean.TRUE, Boolean.FALSE);
        //@ check a.get() == (r ? Boolean.FALSE : Boolean.TRUE);
    }

    public static void weakCompareAndSetAcquire() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        boolean r = a.weakCompareAndSetAcquire(Boolean.FALSE, null);
        //@ check !r && a.get() == Boolean.TRUE;
        r = a.weakCompareAndSetAcquire(Boolean.TRUE, Boolean.FALSE);
        //@ check a.get() == (r ? Boolean.FALSE : Boolean.TRUE);
    }

    public static void weakCompareAndSetRelease() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        boolean r = a.weakCompareAndSetRelease(Boolean.FALSE, null);
        //@ check !r && a.get() == Boolean.TRUE;
        r = a.weakCompareAndSetRelease(Boolean.TRUE, Boolean.FALSE);
        //@ check a.get() == (r ? Boolean.FALSE : Boolean.TRUE);
    }

    public static void weakCompareAndSet() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        boolean r = a.weakCompareAndSet(Boolean.FALSE, null);
        //@ check !r && a.get() == Boolean.TRUE;
        r = a.weakCompareAndSet(Boolean.TRUE, Boolean.FALSE);
        //@ check a.get() == (r ? Boolean.FALSE : Boolean.TRUE);
    }

    public static void getAndUpdate() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        /*@ nullable */ Object r = a.getAndUpdate(x -> x);
        //@ check r == Boolean.TRUE;
    }

    public static void getAndUpdate_null() {
        boolean thrown = false;
        try {
            new AtomicReference<Object>(Boolean.TRUE).getAndUpdate(null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void updateAndGet() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        /*@ nullable */ Object r = a.updateAndGet(x -> x);
        //@ check r == a.get();
    }

    public static void updateAndGet_null() {
        boolean thrown = false;
        try {
            new AtomicReference<Object>(Boolean.TRUE).updateAndGet(null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void getAndAccumulate() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        /*@ nullable */ Object r = a.getAndAccumulate(Boolean.FALSE, (x, y) -> y);
        //@ check r == Boolean.TRUE;
    }

    public static void getAndAccumulate_null() {
        boolean thrown = false;
        try {
            new AtomicReference<Object>(Boolean.TRUE).getAndAccumulate(Boolean.FALSE, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void accumulateAndGet() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        /*@ nullable */ Object r = a.accumulateAndGet(Boolean.FALSE, (x, y) -> y);
        //@ check r == a.get();
    }

    public static void accumulateAndGet_null() {
        boolean thrown = false;
        try {
            new AtomicReference<Object>(Boolean.TRUE).accumulateAndGet(Boolean.FALSE, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void wrong_getAndUpdate() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        a.getAndUpdate(x -> x);
        //@ check a.get() != Boolean.TRUE;
    }

    public static void text() {
        AtomicReference<Object> a = new AtomicReference<Object>(Boolean.TRUE);
        String s = a.toString();
        //@ check s != null;
    }
}
