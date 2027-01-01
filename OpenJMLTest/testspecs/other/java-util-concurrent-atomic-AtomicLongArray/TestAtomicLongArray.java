import java.util.concurrent.atomic.*;
import java.util.function.*;

public class TestAtomicLongArray {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_length(3);
        construct_array(new long[] { 9L, 5L });
        construct_copy();
        construct_negative();
        construct_null();
        get_high();
        set_low();
        compareAndSet_high();
        others(new AtomicLongArray(new long[] { 9L, 5L }), 0, 1);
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
        getAndIncrement();
        getAndDecrement();
        incrementAndGet();
        decrementAndGet();
        getAndAdd();
        addAndGet();
        arithmetic(new AtomicLongArray(new long[] { 9L, 5L }), 1, 3L);
        text();
        System.out.println("DONE");
    }

    public static void construct_length(int n) {
        //@ assume n >= 0;
        AtomicLongArray a = new AtomicLongArray(n);
        //@ check a.length() == n && (\forall int i; 0 <= i < n; a.get(i) == 0);
    }

    public static void construct_array(long[] b) {
        AtomicLongArray a = new AtomicLongArray(b);
        //@ check a.length() == b.length && (\forall int i; 0 <= i < b.length; a.get(i) == b[i]);
    }

    public static void construct_copy() {
        long[] b = { 5L, 5L };
        AtomicLongArray a = new AtomicLongArray(b);
        b[1] = 7L;
        //@ check a.get(1) == 5L;
        a.set(0, 7L);
        //@ check b[0] == 5L;
    }

    public static void construct_negative() {
        boolean thrown = false;
        try {
            new AtomicLongArray(-1);
        } catch (NegativeArraySizeException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void construct_null() {
        boolean thrown = false;
        try {
            new AtomicLongArray((long[]) null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void get_high() {
        boolean thrown = false;
        try {
            new AtomicLongArray(new long[] { 9L, 5L }).get(2);
        } catch (IndexOutOfBoundsException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void set_low() {
        boolean thrown = false;
        try {
            new AtomicLongArray(new long[] { 9L, 5L }).set(-1, 5L);
        } catch (IndexOutOfBoundsException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void compareAndSet_high() {
        boolean thrown = false;
        try {
            new AtomicLongArray(new long[] { 9L, 5L }).compareAndSet(2, 5L, 7L);
        } catch (IndexOutOfBoundsException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void others(AtomicLongArray a, int i, int j) {
        //@ assume 0 <= i < a.length() && 0 <= j < a.length() && i != j;
        long old = a.get(j);
        a.set(i, 5L);
        a.getAndSet(i, 7L);
        //@ check a.get(j) == old && a.get(i) == 7L;
    }

    public static void set() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        a.set(1, 7L);
        //@ check a.get(1) == 7L;
        a.set(1, 9L);
        //@ check a.get(1) == 9L;
    }

    public static void lazySet() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        a.lazySet(1, 7L);
        //@ check a.get(1) == 7L;
        a.lazySet(1, 9L);
        //@ check a.get(1) == 9L;
    }

    public static void setPlain() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        a.setPlain(1, 7L);
        //@ check a.get(1) == 7L;
        a.setPlain(1, 9L);
        //@ check a.get(1) == 9L;
    }

    public static void setOpaque() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        a.setOpaque(1, 7L);
        //@ check a.get(1) == 7L;
        a.setOpaque(1, 9L);
        //@ check a.get(1) == 9L;
    }

    public static void setRelease() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        a.setRelease(1, 7L);
        //@ check a.get(1) == 7L;
        a.setRelease(1, 9L);
        //@ check a.get(1) == 9L;
    }

    public static void getPlain() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.getPlain(1);
        //@ check r == 5L;
    }

    public static void getOpaque() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.getOpaque(1);
        //@ check r == 5L;
    }

    public static void getAcquire() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.getAcquire(1);
        //@ check r == 5L;
    }

    public static void getAndSet() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.getAndSet(1, 7L);
        //@ check r == 5L && a.get(1) == 7L;
    }

    public static void compareAndSet() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        boolean r = a.compareAndSet(1, 5L, 7L);
        //@ check r && a.get(1) == 7L;
        r = a.compareAndSet(1, 5L, 9L);
        //@ check !r && a.get(1) == 7L;
    }

    public static void compareAndExchange() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.compareAndExchange(1, 5L, 7L);
        //@ check r == 5L && a.get(1) == 7L;
        r = a.compareAndExchange(1, 5L, 9L);
        //@ check r == 7L && a.get(1) == 7L;
    }

    public static void compareAndExchangeAcquire() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.compareAndExchangeAcquire(1, 5L, 7L);
        //@ check r == 5L && a.get(1) == 7L;
        r = a.compareAndExchangeAcquire(1, 5L, 9L);
        //@ check r == 7L && a.get(1) == 7L;
    }

    public static void compareAndExchangeRelease() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.compareAndExchangeRelease(1, 5L, 7L);
        //@ check r == 5L && a.get(1) == 7L;
        r = a.compareAndExchangeRelease(1, 5L, 9L);
        //@ check r == 7L && a.get(1) == 7L;
    }

    public static void weakCompareAndSetPlain() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        boolean r = a.weakCompareAndSetPlain(1, 7L, 9L);
        //@ check !r && a.get(1) == 5L;
        r = a.weakCompareAndSetPlain(1, 5L, 7L);
        //@ check a.get(1) == (r ? 7L : 5L);
    }

    public static void weakCompareAndSetVolatile() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        boolean r = a.weakCompareAndSetVolatile(1, 7L, 9L);
        //@ check !r && a.get(1) == 5L;
        r = a.weakCompareAndSetVolatile(1, 5L, 7L);
        //@ check a.get(1) == (r ? 7L : 5L);
    }

    public static void weakCompareAndSetAcquire() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        boolean r = a.weakCompareAndSetAcquire(1, 7L, 9L);
        //@ check !r && a.get(1) == 5L;
        r = a.weakCompareAndSetAcquire(1, 5L, 7L);
        //@ check a.get(1) == (r ? 7L : 5L);
    }

    public static void weakCompareAndSetRelease() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        boolean r = a.weakCompareAndSetRelease(1, 7L, 9L);
        //@ check !r && a.get(1) == 5L;
        r = a.weakCompareAndSetRelease(1, 5L, 7L);
        //@ check a.get(1) == (r ? 7L : 5L);
    }

    public static void weakCompareAndSet() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        boolean r = a.weakCompareAndSet(1, 7L, 9L);
        //@ check !r && a.get(1) == 5L;
        r = a.weakCompareAndSet(1, 5L, 7L);
        //@ check a.get(1) == (r ? 7L : 5L);
    }

    public static void getAndUpdate() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.getAndUpdate(1, x -> x / 2);
        //@ check r == 5L;
    }

    public static void getAndUpdate_null() {
        boolean thrown = false;
        try {
            new AtomicLongArray(new long[] { 9L, 5L }).getAndUpdate(1, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void updateAndGet() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.updateAndGet(1, x -> x / 2);
        //@ check r == a.get(1);
    }

    public static void updateAndGet_null() {
        boolean thrown = false;
        try {
            new AtomicLongArray(new long[] { 9L, 5L }).updateAndGet(1, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void getAndAccumulate() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.getAndAccumulate(1, 7L, (x, y) -> x > y ? x : y);
        //@ check r == 5L;
    }

    public static void getAndAccumulate_null() {
        boolean thrown = false;
        try {
            new AtomicLongArray(new long[] { 9L, 5L }).getAndAccumulate(1, 7L, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void accumulateAndGet() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.accumulateAndGet(1, 7L, (x, y) -> x > y ? x : y);
        //@ check r == a.get(1);
    }

    public static void accumulateAndGet_null() {
        boolean thrown = false;
        try {
            new AtomicLongArray(new long[] { 9L, 5L }).accumulateAndGet(1, 7L, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void wrong_getAndUpdate() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        a.getAndUpdate(1, x -> x / 2);
        //@ check a.get(1) != 2L;
    }

    public static void getAndIncrement() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.getAndIncrement(1);
        //@ check r == 5 && a.get(1) == 6;
    }

    public static void getAndDecrement() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.getAndDecrement(1);
        //@ check r == 5 && a.get(1) == 4;
    }

    public static void incrementAndGet() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.incrementAndGet(1);
        //@ check r == 6 && a.get(1) == 6;
    }

    public static void decrementAndGet() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.decrementAndGet(1);
        //@ check r == 4 && a.get(1) == 4;
    }

    public static void getAndAdd() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.getAndAdd(1, -15L);
        //@ check r == 5 && a.get(1) == -10;
    }

    public static void addAndGet() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        long r = a.addAndGet(1, -15L);
        //@ check r == -10 && a.get(1) == -10;
    }

    public static void arithmetic(AtomicLongArray a, int i, long d) {
        //@ assume 0 <= i < a.length();
        //@ assume 0 <= a.get(i) <= 1000 && 0 <= d <= 1000;
        //@ ghost long old = a.get(i);
        a.getAndAdd(i, d);
        a.incrementAndGet(i);
        //@ check a.get(i) == old + d + 1;
    }

    public static void text() {
        AtomicLongArray a = new AtomicLongArray(new long[] { 9L, 5L });
        String s = a.toString();
        //@ check s != null;
    }
}
