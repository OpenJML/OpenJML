import java.math.MathContext;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicLong;

// Library methods at the limits of int and long. A call that overflows violates the method's precondition; before the
// fix of #1359 the postcondition was contradictory, or gave a value out of range, without a warning.
public class TestJava {

    public static void incrementAndGet() {
        new AtomicInteger(Integer.MAX_VALUE).incrementAndGet(); // ERROR
    }

    public static void getAndIncrement() {
        AtomicInteger a = new AtomicInteger(Integer.MAX_VALUE);
        a.getAndIncrement(); // ERROR
        //@ assert a.get() > 0;
    }

    public static void decrementAndGet() {
        new AtomicLong(Long.MIN_VALUE).decrementAndGet(); // ERROR
    }

    public static void addAndGet() {
        new AtomicInteger(Integer.MAX_VALUE).addAndGet(1); // ERROR
    }

    public static void toNanos() {
        //@ assert TimeUnit.DAYS.toNanos(Long.MIN_VALUE) == Long.MIN_VALUE; // saturates
    }

    //@ requires a.get() < Integer.MAX_VALUE;
    public static void inRange(AtomicInteger a) {
        int old = a.get();
        int r = a.incrementAndGet();
        //@ assert r == old + 1;
    }

    // A hash code wraps
    public static void mathContextHash() {
        MathContext m = MathContext.DECIMAL32;
        int h = m.hashCode();
        long unbounded = m.getRoundingMode().hashCode() * 59L + m.getPrecision();
        //@ assert h == unbounded; // ERROR
    }

    // Narrowing methods truncate, without a warning
    public static void narrowing() {
        int i = new AtomicLong(1L << 40).intValue();
        //@ assert i == 0;
        i = Long.valueOf((1L << 40) + 3).intValue();
        //@ assert i == 3;
    }

    public static void longHashCode() {
        int i = Long.valueOf(1L << 40).hashCode();
        //@ assert i == 256;
    }

    public static void toHexString() {
        String s = Integer.toHexString(-1);
        //@ assert Long.parseLong(s, 16) == 0xffff_ffffL;
    }

    public static void asSignedInt() {
        //@ assert Long.asSignedInt(0xffff_ffffL) == -1;
    }

    // The specs above are not contradictory
    public static void consistent() {
        new AtomicLong(1L << 40).intValue();
        Long.valueOf(1L << 40).hashCode();
        Integer.toHexString(-1);
        //@ assert false; // ERROR
    }
}
