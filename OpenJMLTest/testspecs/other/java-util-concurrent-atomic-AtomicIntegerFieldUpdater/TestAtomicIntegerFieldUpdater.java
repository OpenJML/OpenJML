import java.util.concurrent.atomic.*;

public class TestAtomicIntegerFieldUpdater {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        newUpdater();
        newUpdater_none();
        set(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        lazySet(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        get(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndSet(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        compareAndSet(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        weakCompareAndSet(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndUpdate(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndUpdate_null(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        updateAndGet(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        updateAndGet_null(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndAccumulate(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndAccumulate_null(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        accumulateAndGet(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        accumulateAndGet_null(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndIncrement(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndDecrement(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        incrementAndGet(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        decrementAndGet(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndAdd(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        addAndGet(AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        System.out.println("DONE");
    }

    static class Cell {
        volatile int v;
        volatile int w;
    }

    public static void newUpdater() {
        AtomicIntegerFieldUpdater<Cell> u = AtomicIntegerFieldUpdater.newUpdater(Cell.class, "v");
        //@ check u != null;
    }

    public static void newUpdater_none() {
        boolean thrown = false;
        try {
            AtomicIntegerFieldUpdater.newUpdater(Cell.class, "none");
        } catch (RuntimeException e) {
            thrown = true;
        }
        // The specification does not say that there must be an exception
        int k = thrown ? 1 : 0;
        //@ check k == 0 || k == 1;
    }

    public static void set(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.set(x, 7);
        //@ check u.get(x) == 7;
    }

    public static void lazySet(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.lazySet(x, 7);
        //@ check u.get(x) == 7;
    }

    public static void get(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5);
        int r = u.get(x);
        //@ check r == 5;
    }

    public static void getAndSet(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5);
        int r = u.getAndSet(x, 7);
        //@ check r == 5 && u.get(x) == 7;
    }

    public static void compareAndSet(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5);
        boolean r = u.compareAndSet(x, 5, 7);
        //@ check r && u.get(x) == 7;
        r = u.compareAndSet(x, 5, 9);
        //@ check !r && u.get(x) == 7;
    }

    public static void weakCompareAndSet(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5);
        boolean r = u.weakCompareAndSet(x, 7, 9);
        //@ check !r && u.get(x) == 5;
        r = u.weakCompareAndSet(x, 5, 7);
        //@ check u.get(x) == (r ? 7 : 5);
    }

    public static void getAndUpdate(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5);
        int r = u.getAndUpdate(x, v -> v / 2);
        //@ check r == 5;
    }

    public static void getAndUpdate_null(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        boolean thrown = false;
        try {
            u.getAndUpdate(x, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void updateAndGet(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5);
        int r = u.updateAndGet(x, v -> v / 2);
        //@ check r == u.get(x);
    }

    public static void updateAndGet_null(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        boolean thrown = false;
        try {
            u.updateAndGet(x, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void getAndAccumulate(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5);
        int r = u.getAndAccumulate(x, 7, (v, w) -> v > w ? v : w);
        //@ check r == 5;
    }

    public static void getAndAccumulate_null(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        boolean thrown = false;
        try {
            u.getAndAccumulate(x, 7, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void accumulateAndGet(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5);
        int r = u.accumulateAndGet(x, 7, (v, w) -> v > w ? v : w);
        //@ check r == u.get(x);
    }

    public static void accumulateAndGet_null(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        boolean thrown = false;
        try {
            u.accumulateAndGet(x, 7, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void getAndIncrement(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5);
        int r = u.getAndIncrement(x);
        //@ check r == 5 && u.get(x) == 6;
    }

    public static void getAndDecrement(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5);
        int r = u.getAndDecrement(x);
        //@ check r == 5 && u.get(x) == 4;
    }

    public static void incrementAndGet(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5);
        int r = u.incrementAndGet(x);
        //@ check r == 6 && u.get(x) == 6;
    }

    public static void decrementAndGet(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5);
        int r = u.decrementAndGet(x);
        //@ check r == 4 && u.get(x) == 4;
    }

    public static void getAndAdd(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5);
        int r = u.getAndAdd(x, -15);
        //@ check r == 5 && u.get(x) == -10;
    }

    public static void addAndGet(AtomicIntegerFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5);
        int r = u.addAndGet(x, -15);
        //@ check r == -10 && u.get(x) == -10;
    }
}
