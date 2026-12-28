import java.util.concurrent.atomic.AtomicLong;
public class TestAtomicLong {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc();
        wrong_esc_1();
        wrong_esc_2();
        wrong_esc_3();
        lazySet();
        wrong_lazySet();
        compareAndSet();
        wrong_compareAndSet_1();
        wrong_compareAndSet_2();
        getAndModify();
        wrong_getAndModify_1();
        wrong_getAndModify_2();
        wrong_getAndModify_3();
        wrong_getAndModify_4();
        modifyAndGet();
        wrong_modifyAndGet_1();
        wrong_modifyAndGet_2();
        wrong_modifyAndGet_3();
        update();
        wrong_update_1();
        wrong_update_2();
        wrong_update_3();
        wrong_update_4();
        conversions();
        wrong_conversions_1();
        wrong_conversions_2();
        wrong_conversions_3();
        System.out.println("DONE");
    }

    public static void esc() {
        AtomicLong a = new AtomicLong();
        //@ check a.get() == 0;
        AtomicLong b = new AtomicLong(7);
        //@ check b.get() == 7;
        a.set(3);
        //@ check a.get() == 3;
    }

    public static void lazySet() {
        AtomicLong a = new AtomicLong(7);
        // FIXME - lazySet is not fully modeled: the specs treat it as set(); its weaker
        //         memory-ordering guarantees toward other threads are not modeled
        a.lazySet(3);
        //@ check a.get() == 3;
    }

    public static void compareAndSet() {
        AtomicLong a = new AtomicLong(5);
        boolean r = a.compareAndSet(5, 6);
        //@ check r && a.get() == 6;
        r = a.compareAndSet(5, 7);
        //@ check !r && a.get() == 6;
    }

    public static void getAndModify() {
        AtomicLong a = new AtomicLong(5);
        long r = a.getAndIncrement();
        //@ check r == 5 && a.get() == 6;
        r = a.getAndDecrement();
        //@ check r == 6 && a.get() == 5;
        r = a.getAndAdd(10);
        //@ check r == 5 && a.get() == 15;
        r = a.getAndSet(3);
        //@ check r == 15 && a.get() == 3;
    }

    public static void modifyAndGet() {
        AtomicLong a = new AtomicLong(5);
        long r = a.incrementAndGet();
        //@ check r == 6 && a.get() == 6;
        r = a.decrementAndGet();
        //@ check r == 5 && a.get() == 5;
        r = a.addAndGet(10);
        //@ check r == 15 && a.get() == 15;
    }

    public static void update() {
        AtomicLong a = new AtomicLong(5);
        long old = a.get();
        long r = a.getAndUpdate(x -> x + 1);
        //@ check r == old;
        r = a.updateAndGet(x -> x + 1);
        //@ check r == a.get();
        old = a.get();
        r = a.getAndAccumulate(3, (x, y) -> x + y);
        //@ check r == old;
        r = a.accumulateAndGet(3, (x, y) -> x + y);
        //@ check r == a.get();
    }

    public static void conversions() {
        AtomicLong a = new AtomicLong(7);
        int i = a.intValue();
        //@ check i == 7;
        long n = a.longValue();
        //@ check n == 7L;
        // FIXME - float: float f = a.floatValue(); //@ check f == 7.0f;
        // FIXME - double: double d = a.doubleValue(); //@ check d == 7.0;
        // FIXME - toString is not fully modeled: the specs do not say what string it returns
        String s = a.toString();
        //@ check s != null;
    }

    public static void wrong_esc_1() {
        AtomicLong a = new AtomicLong();
        //@ check a.get() != 0;
    }

    public static void wrong_esc_2() {
        AtomicLong b = new AtomicLong(7);
        //@ check b.get() != 7;
    }

    public static void wrong_esc_3() {
        AtomicLong a = new AtomicLong();
        a.set(3);
        //@ check a.get() != 3;
    }

    public static void wrong_lazySet() {
        AtomicLong a = new AtomicLong(7);
        // FIXME - lazySet is not fully modeled: the specs treat it as set(); its weaker
        //         memory-ordering guarantees toward other threads are not modeled
        a.lazySet(3);
        //@ check a.get() != 3;
    }

    public static void wrong_compareAndSet_1() {
        AtomicLong a = new AtomicLong(5);
        boolean r = a.compareAndSet(5, 6);
        //@ check !(r && a.get() == 6);
    }

    public static void wrong_compareAndSet_2() {
        AtomicLong a = new AtomicLong(5);
        boolean r = a.compareAndSet(5, 6);
        r = a.compareAndSet(5, 7);
        //@ check !(!r && a.get() == 6);
    }

    public static void wrong_getAndModify_1() {
        AtomicLong a = new AtomicLong(5);
        long r = a.getAndIncrement();
        //@ check !(r == 5 && a.get() == 6);
    }

    public static void wrong_getAndModify_2() {
        AtomicLong a = new AtomicLong(5);
        long r = a.getAndIncrement();
        r = a.getAndDecrement();
        //@ check !(r == 6 && a.get() == 5);
    }

    public static void wrong_getAndModify_3() {
        AtomicLong a = new AtomicLong(5);
        long r = a.getAndIncrement();
        r = a.getAndDecrement();
        r = a.getAndAdd(10);
        //@ check !(r == 5 && a.get() == 15);
    }

    public static void wrong_getAndModify_4() {
        AtomicLong a = new AtomicLong(5);
        long r = a.getAndIncrement();
        r = a.getAndDecrement();
        r = a.getAndAdd(10);
        r = a.getAndSet(3);
        //@ check !(r == 15 && a.get() == 3);
    }

    public static void wrong_modifyAndGet_1() {
        AtomicLong a = new AtomicLong(5);
        long r = a.incrementAndGet();
        //@ check !(r == 6 && a.get() == 6);
    }

    public static void wrong_modifyAndGet_2() {
        AtomicLong a = new AtomicLong(5);
        long r = a.incrementAndGet();
        r = a.decrementAndGet();
        //@ check !(r == 5 && a.get() == 5);
    }

    public static void wrong_modifyAndGet_3() {
        AtomicLong a = new AtomicLong(5);
        long r = a.incrementAndGet();
        r = a.decrementAndGet();
        r = a.addAndGet(10);
        //@ check !(r == 15 && a.get() == 15);
    }

    public static void wrong_update_1() {
        AtomicLong a = new AtomicLong(5);
        long old = a.get();
        long r = a.getAndUpdate(x -> x + 1);
        //@ check r != old;
    }

    public static void wrong_update_2() {
        AtomicLong a = new AtomicLong(5);
        long old = a.get();
        long r = a.getAndUpdate(x -> x + 1);
        r = a.updateAndGet(x -> x + 1);
        //@ check r != a.get();
    }

    public static void wrong_update_3() {
        AtomicLong a = new AtomicLong(5);
        long old = a.get();
        long r = a.getAndUpdate(x -> x + 1);
        r = a.updateAndGet(x -> x + 1);
        old = a.get();
        r = a.getAndAccumulate(3, (x, y) -> x + y);
        //@ check r != old;
    }

    public static void wrong_update_4() {
        AtomicLong a = new AtomicLong(5);
        long old = a.get();
        long r = a.getAndUpdate(x -> x + 1);
        r = a.updateAndGet(x -> x + 1);
        old = a.get();
        r = a.getAndAccumulate(3, (x, y) -> x + y);
        r = a.accumulateAndGet(3, (x, y) -> x + y);
        //@ check r != a.get();
    }

    public static void wrong_conversions_1() {
        AtomicLong a = new AtomicLong(7);
        int i = a.intValue();
        //@ check i != 7;
    }

    public static void wrong_conversions_2() {
        AtomicLong a = new AtomicLong(7);
        int i = a.intValue();
        long n = a.longValue();
        //@ check n != 7L;
    }

    public static void wrong_conversions_3() {
        AtomicLong a = new AtomicLong(7);
        int i = a.intValue();
        long n = a.longValue();
        String s = a.toString();
        //@ check s == null;
    }
}
