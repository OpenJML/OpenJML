import java.util.concurrent.atomic.*;
import java.util.function.*;

public class TestAtomicIntegerArray {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_length(3);
        construct_array(new int[] { 9, 5 });
        construct_copy();
        construct_negative();
        construct_null();
        get_high();
        set_low();
        compareAndSet_high();
        others(new AtomicIntegerArray(new int[] { 9, 5 }), 0, 1);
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
        arithmetic(new AtomicIntegerArray(new int[] { 9, 5 }), 1, 3);
        text();
        System.out.println("DONE");
    }

    public static void construct_length(int n) {
        //@ assume n >= 0;
        AtomicIntegerArray a = new AtomicIntegerArray(n);
        //@ check a.length() == n && (\forall int i; 0 <= i < n; a.get(i) == 0);
    }

    public static void construct_array(int[] b) {
        AtomicIntegerArray a = new AtomicIntegerArray(b);
        //@ check a.length() == b.length && (\forall int i; 0 <= i < b.length; a.get(i) == b[i]);
    }

    public static void construct_copy() {
        int[] b = { 5, 5 };
        AtomicIntegerArray a = new AtomicIntegerArray(b);
        b[1] = 7;
        //@ check a.get(1) == 5;
        a.set(0, 7);
        //@ check b[0] == 5;
    }

    public static void construct_negative() {
        boolean thrown = false;
        try {
            new AtomicIntegerArray(-1);
        } catch (NegativeArraySizeException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void construct_null() {
        boolean thrown = false;
        try {
            new AtomicIntegerArray((int[]) null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void get_high() {
        boolean thrown = false;
        try {
            new AtomicIntegerArray(new int[] { 9, 5 }).get(2);
        } catch (IndexOutOfBoundsException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void set_low() {
        boolean thrown = false;
        try {
            new AtomicIntegerArray(new int[] { 9, 5 }).set(-1, 5);
        } catch (IndexOutOfBoundsException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void compareAndSet_high() {
        boolean thrown = false;
        try {
            new AtomicIntegerArray(new int[] { 9, 5 }).compareAndSet(2, 5, 7);
        } catch (IndexOutOfBoundsException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void others(AtomicIntegerArray a, int i, int j) {
        //@ assume 0 <= i < a.length() && 0 <= j < a.length() && i != j;
        int old = a.get(j);
        a.set(i, 5);
        a.getAndSet(i, 7);
        //@ check a.get(j) == old && a.get(i) == 7;
    }

    public static void set() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        a.set(1, 7);
        //@ check a.get(1) == 7;
        a.set(1, 9);
        //@ check a.get(1) == 9;
    }

    public static void lazySet() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        a.lazySet(1, 7);
        //@ check a.get(1) == 7;
        a.lazySet(1, 9);
        //@ check a.get(1) == 9;
    }

    public static void setPlain() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        a.setPlain(1, 7);
        //@ check a.get(1) == 7;
        a.setPlain(1, 9);
        //@ check a.get(1) == 9;
    }

    public static void setOpaque() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        a.setOpaque(1, 7);
        //@ check a.get(1) == 7;
        a.setOpaque(1, 9);
        //@ check a.get(1) == 9;
    }

    public static void setRelease() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        a.setRelease(1, 7);
        //@ check a.get(1) == 7;
        a.setRelease(1, 9);
        //@ check a.get(1) == 9;
    }

    public static void getPlain() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.getPlain(1);
        //@ check r == 5;
    }

    public static void getOpaque() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.getOpaque(1);
        //@ check r == 5;
    }

    public static void getAcquire() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.getAcquire(1);
        //@ check r == 5;
    }

    public static void getAndSet() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.getAndSet(1, 7);
        //@ check r == 5 && a.get(1) == 7;
    }

    public static void compareAndSet() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        boolean r = a.compareAndSet(1, 5, 7);
        //@ check r && a.get(1) == 7;
        r = a.compareAndSet(1, 5, 9);
        //@ check !r && a.get(1) == 7;
    }

    public static void compareAndExchange() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.compareAndExchange(1, 5, 7);
        //@ check r == 5 && a.get(1) == 7;
        r = a.compareAndExchange(1, 5, 9);
        //@ check r == 7 && a.get(1) == 7;
    }

    public static void compareAndExchangeAcquire() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.compareAndExchangeAcquire(1, 5, 7);
        //@ check r == 5 && a.get(1) == 7;
        r = a.compareAndExchangeAcquire(1, 5, 9);
        //@ check r == 7 && a.get(1) == 7;
    }

    public static void compareAndExchangeRelease() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.compareAndExchangeRelease(1, 5, 7);
        //@ check r == 5 && a.get(1) == 7;
        r = a.compareAndExchangeRelease(1, 5, 9);
        //@ check r == 7 && a.get(1) == 7;
    }

    public static void weakCompareAndSetPlain() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        boolean r = a.weakCompareAndSetPlain(1, 7, 9);
        //@ check !r && a.get(1) == 5;
        r = a.weakCompareAndSetPlain(1, 5, 7);
        //@ check a.get(1) == (r ? 7 : 5);
    }

    public static void weakCompareAndSetVolatile() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        boolean r = a.weakCompareAndSetVolatile(1, 7, 9);
        //@ check !r && a.get(1) == 5;
        r = a.weakCompareAndSetVolatile(1, 5, 7);
        //@ check a.get(1) == (r ? 7 : 5);
    }

    public static void weakCompareAndSetAcquire() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        boolean r = a.weakCompareAndSetAcquire(1, 7, 9);
        //@ check !r && a.get(1) == 5;
        r = a.weakCompareAndSetAcquire(1, 5, 7);
        //@ check a.get(1) == (r ? 7 : 5);
    }

    public static void weakCompareAndSetRelease() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        boolean r = a.weakCompareAndSetRelease(1, 7, 9);
        //@ check !r && a.get(1) == 5;
        r = a.weakCompareAndSetRelease(1, 5, 7);
        //@ check a.get(1) == (r ? 7 : 5);
    }

    public static void weakCompareAndSet() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        boolean r = a.weakCompareAndSet(1, 7, 9);
        //@ check !r && a.get(1) == 5;
        r = a.weakCompareAndSet(1, 5, 7);
        //@ check a.get(1) == (r ? 7 : 5);
    }

    public static void getAndUpdate() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.getAndUpdate(1, x -> x / 2);
        //@ check r == 5;
    }

    public static void getAndUpdate_null() {
        boolean thrown = false;
        try {
            new AtomicIntegerArray(new int[] { 9, 5 }).getAndUpdate(1, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void updateAndGet() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.updateAndGet(1, x -> x / 2);
        //@ check r == a.get(1);
    }

    public static void updateAndGet_null() {
        boolean thrown = false;
        try {
            new AtomicIntegerArray(new int[] { 9, 5 }).updateAndGet(1, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void getAndAccumulate() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.getAndAccumulate(1, 7, (x, y) -> x > y ? x : y);
        //@ check r == 5;
    }

    public static void getAndAccumulate_null() {
        boolean thrown = false;
        try {
            new AtomicIntegerArray(new int[] { 9, 5 }).getAndAccumulate(1, 7, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void accumulateAndGet() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.accumulateAndGet(1, 7, (x, y) -> x > y ? x : y);
        //@ check r == a.get(1);
    }

    public static void accumulateAndGet_null() {
        boolean thrown = false;
        try {
            new AtomicIntegerArray(new int[] { 9, 5 }).accumulateAndGet(1, 7, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void wrong_getAndUpdate() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        a.getAndUpdate(1, x -> x / 2);
        //@ check a.get(1) != 2;
    }

    public static void getAndIncrement() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.getAndIncrement(1);
        //@ check r == 5 && a.get(1) == 6;
    }

    public static void getAndDecrement() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.getAndDecrement(1);
        //@ check r == 5 && a.get(1) == 4;
    }

    public static void incrementAndGet() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.incrementAndGet(1);
        //@ check r == 6 && a.get(1) == 6;
    }

    public static void decrementAndGet() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.decrementAndGet(1);
        //@ check r == 4 && a.get(1) == 4;
    }

    public static void getAndAdd() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.getAndAdd(1, -15);
        //@ check r == 5 && a.get(1) == -10;
    }

    public static void addAndGet() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        int r = a.addAndGet(1, -15);
        //@ check r == -10 && a.get(1) == -10;
    }

    public static void arithmetic(AtomicIntegerArray a, int i, int d) {
        //@ assume 0 <= i < a.length();
        //@ assume 0 <= a.get(i) <= 1000 && 0 <= d <= 1000;
        //@ ghost int old = a.get(i);
        a.getAndAdd(i, d);
        a.incrementAndGet(i);
        //@ check a.get(i) == old + d + 1;
    }

    public static void text() {
        AtomicIntegerArray a = new AtomicIntegerArray(new int[] { 9, 5 });
        String s = a.toString();
        //@ check s != null;
    }
}
