import java.util.concurrent.atomic.*;
import java.util.function.*;

public class TestAtomicReferenceArray {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_length(3);
        construct_array(new Object[] { Boolean.FALSE, Boolean.TRUE });
        construct_copy();
        construct_negative();
        construct_null();
        get_high();
        set_low();
        compareAndSet_high();
        others(new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE }), 0, 1);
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

    public static void construct_length(int n) {
        //@ assume n >= 0;
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(n);
        //@ check a.length() == n && (\forall int i; 0 <= i < n; a.get(i) == null);
    }

    public static void construct_array(Object[] b) {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(b);
        //@ check a.length() == b.length && (\forall int i; 0 <= i < b.length; a.get(i) == b[i]);
    }

    public static void construct_copy() {
        Object[] b = { Boolean.TRUE, Boolean.TRUE };
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(b);
        b[1] = Boolean.FALSE;
        //@ check a.get(1) == Boolean.TRUE;
        a.set(0, Boolean.FALSE);
        //@ check b[0] == Boolean.TRUE;
    }

    public static void construct_negative() {
        boolean thrown = false;
        try {
            new AtomicReferenceArray<Object>(-1);
        } catch (NegativeArraySizeException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void construct_null() {
        boolean thrown = false;
        try {
            new AtomicReferenceArray<Object>((Object[]) null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void get_high() {
        boolean thrown = false;
        try {
            new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE }).get(2);
        } catch (IndexOutOfBoundsException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void set_low() {
        boolean thrown = false;
        try {
            new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE }).set(-1, Boolean.TRUE);
        } catch (IndexOutOfBoundsException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void compareAndSet_high() {
        boolean thrown = false;
        try {
            new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE }).compareAndSet(2, Boolean.TRUE, Boolean.FALSE);
        } catch (IndexOutOfBoundsException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void others(AtomicReferenceArray<Object> a, int i, int j) {
        //@ assume 0 <= i < a.length() && 0 <= j < a.length() && i != j;
        /*@ nullable */ Object old = a.get(j);
        a.set(i, Boolean.TRUE);
        a.getAndSet(i, Boolean.FALSE);
        //@ check a.get(j) == old && a.get(i) == Boolean.FALSE;
    }

    public static void set() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        a.set(1, Boolean.FALSE);
        //@ check a.get(1) == Boolean.FALSE;
        a.set(1, null);
        //@ check a.get(1) == null;
    }

    public static void lazySet() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        a.lazySet(1, Boolean.FALSE);
        //@ check a.get(1) == Boolean.FALSE;
        a.lazySet(1, null);
        //@ check a.get(1) == null;
    }

    public static void setPlain() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        a.setPlain(1, Boolean.FALSE);
        //@ check a.get(1) == Boolean.FALSE;
        a.setPlain(1, null);
        //@ check a.get(1) == null;
    }

    public static void setOpaque() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        a.setOpaque(1, Boolean.FALSE);
        //@ check a.get(1) == Boolean.FALSE;
        a.setOpaque(1, null);
        //@ check a.get(1) == null;
    }

    public static void setRelease() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        a.setRelease(1, Boolean.FALSE);
        //@ check a.get(1) == Boolean.FALSE;
        a.setRelease(1, null);
        //@ check a.get(1) == null;
    }

    public static void getPlain() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        /*@ nullable */ Object r = a.getPlain(1);
        //@ check r == Boolean.TRUE;
    }

    public static void getOpaque() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        /*@ nullable */ Object r = a.getOpaque(1);
        //@ check r == Boolean.TRUE;
    }

    public static void getAcquire() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        /*@ nullable */ Object r = a.getAcquire(1);
        //@ check r == Boolean.TRUE;
    }

    public static void getAndSet() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        /*@ nullable */ Object r = a.getAndSet(1, Boolean.FALSE);
        //@ check r == Boolean.TRUE && a.get(1) == Boolean.FALSE;
    }

    public static void compareAndSet() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        boolean r = a.compareAndSet(1, Boolean.TRUE, Boolean.FALSE);
        //@ check r && a.get(1) == Boolean.FALSE;
        r = a.compareAndSet(1, Boolean.TRUE, null);
        //@ check !r && a.get(1) == Boolean.FALSE;
    }

    public static void compareAndExchange() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        /*@ nullable */ Object r = a.compareAndExchange(1, Boolean.TRUE, Boolean.FALSE);
        //@ check r == Boolean.TRUE && a.get(1) == Boolean.FALSE;
        r = a.compareAndExchange(1, Boolean.TRUE, null);
        //@ check r == Boolean.FALSE && a.get(1) == Boolean.FALSE;
    }

    public static void compareAndExchangeAcquire() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        /*@ nullable */ Object r = a.compareAndExchangeAcquire(1, Boolean.TRUE, Boolean.FALSE);
        //@ check r == Boolean.TRUE && a.get(1) == Boolean.FALSE;
        r = a.compareAndExchangeAcquire(1, Boolean.TRUE, null);
        //@ check r == Boolean.FALSE && a.get(1) == Boolean.FALSE;
    }

    public static void compareAndExchangeRelease() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        /*@ nullable */ Object r = a.compareAndExchangeRelease(1, Boolean.TRUE, Boolean.FALSE);
        //@ check r == Boolean.TRUE && a.get(1) == Boolean.FALSE;
        r = a.compareAndExchangeRelease(1, Boolean.TRUE, null);
        //@ check r == Boolean.FALSE && a.get(1) == Boolean.FALSE;
    }

    public static void weakCompareAndSetPlain() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        boolean r = a.weakCompareAndSetPlain(1, Boolean.FALSE, null);
        //@ check !r && a.get(1) == Boolean.TRUE;
        r = a.weakCompareAndSetPlain(1, Boolean.TRUE, Boolean.FALSE);
        //@ check a.get(1) == (r ? Boolean.FALSE : Boolean.TRUE);
    }

    public static void weakCompareAndSetVolatile() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        boolean r = a.weakCompareAndSetVolatile(1, Boolean.FALSE, null);
        //@ check !r && a.get(1) == Boolean.TRUE;
        r = a.weakCompareAndSetVolatile(1, Boolean.TRUE, Boolean.FALSE);
        //@ check a.get(1) == (r ? Boolean.FALSE : Boolean.TRUE);
    }

    public static void weakCompareAndSetAcquire() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        boolean r = a.weakCompareAndSetAcquire(1, Boolean.FALSE, null);
        //@ check !r && a.get(1) == Boolean.TRUE;
        r = a.weakCompareAndSetAcquire(1, Boolean.TRUE, Boolean.FALSE);
        //@ check a.get(1) == (r ? Boolean.FALSE : Boolean.TRUE);
    }

    public static void weakCompareAndSetRelease() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        boolean r = a.weakCompareAndSetRelease(1, Boolean.FALSE, null);
        //@ check !r && a.get(1) == Boolean.TRUE;
        r = a.weakCompareAndSetRelease(1, Boolean.TRUE, Boolean.FALSE);
        //@ check a.get(1) == (r ? Boolean.FALSE : Boolean.TRUE);
    }

    public static void weakCompareAndSet() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        boolean r = a.weakCompareAndSet(1, Boolean.FALSE, null);
        //@ check !r && a.get(1) == Boolean.TRUE;
        r = a.weakCompareAndSet(1, Boolean.TRUE, Boolean.FALSE);
        //@ check a.get(1) == (r ? Boolean.FALSE : Boolean.TRUE);
    }

    public static void getAndUpdate() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        /*@ nullable */ Object r = a.getAndUpdate(1, x -> x);
        //@ check r == Boolean.TRUE;
    }

    public static void getAndUpdate_null() {
        boolean thrown = false;
        try {
            new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE }).getAndUpdate(1, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void updateAndGet() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        /*@ nullable */ Object r = a.updateAndGet(1, x -> x);
        //@ check r == a.get(1);
    }

    public static void updateAndGet_null() {
        boolean thrown = false;
        try {
            new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE }).updateAndGet(1, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void getAndAccumulate() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        /*@ nullable */ Object r = a.getAndAccumulate(1, Boolean.FALSE, (x, y) -> y);
        //@ check r == Boolean.TRUE;
    }

    public static void getAndAccumulate_null() {
        boolean thrown = false;
        try {
            new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE }).getAndAccumulate(1, Boolean.FALSE, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void accumulateAndGet() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        /*@ nullable */ Object r = a.accumulateAndGet(1, Boolean.FALSE, (x, y) -> y);
        //@ check r == a.get(1);
    }

    public static void accumulateAndGet_null() {
        boolean thrown = false;
        try {
            new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE }).accumulateAndGet(1, Boolean.FALSE, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void wrong_getAndUpdate() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        a.getAndUpdate(1, x -> x);
        //@ check a.get(1) != Boolean.TRUE;
    }

    public static void text() {
        AtomicReferenceArray<Object> a = new AtomicReferenceArray<Object>(new Object[] { Boolean.FALSE, Boolean.TRUE });
        String s = a.toString();
        //@ check s != null;
    }
}
