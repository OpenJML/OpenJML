import java.util.concurrent.atomic.*;

public class TestAtomicLongFieldUpdater {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        newUpdater();
        newUpdater_none();
        set(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        lazySet(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        get(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndSet(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        compareAndSet(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        weakCompareAndSet(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndUpdate(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndUpdate_null(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        updateAndGet(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        updateAndGet_null(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndAccumulate(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndAccumulate_null(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        accumulateAndGet(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        accumulateAndGet_null(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndIncrement(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndDecrement(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        incrementAndGet(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        decrementAndGet(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        getAndAdd(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        addAndGet(AtomicLongFieldUpdater.newUpdater(Cell.class, "v"), new Cell());
        System.out.println("DONE");
    }

    static class Cell {
        volatile long v;
        volatile long w;
    }

    public static void newUpdater() {
        AtomicLongFieldUpdater<Cell> u = AtomicLongFieldUpdater.newUpdater(Cell.class, "v");
        //@ check u != null;
    }

    public static void newUpdater_none() {
        boolean thrown = false;
        try {
            AtomicLongFieldUpdater.newUpdater(Cell.class, "none");
        } catch (RuntimeException e) {
            thrown = true;
        }
        // The specification does not say that there must be an exception
        int k = thrown ? 1 : 0;
        //@ check k == 0 || k == 1;
    }

    public static void set(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.set(x, 7L);
        //@ check u.get(x) == 7L;
    }

    public static void lazySet(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.lazySet(x, 7L);
        //@ check u.get(x) == 7L;
    }

    public static void get(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5L);
        long r = u.get(x);
        //@ check r == 5L;
    }

    public static void getAndSet(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5L);
        long r = u.getAndSet(x, 7L);
        //@ check r == 5L && u.get(x) == 7L;
    }

    public static void compareAndSet(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5L);
        boolean r = u.compareAndSet(x, 5L, 7L);
        //@ check r && u.get(x) == 7L;
        r = u.compareAndSet(x, 5L, 9L);
        //@ check !r && u.get(x) == 7L;
    }

    public static void weakCompareAndSet(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5L);
        boolean r = u.weakCompareAndSet(x, 7L, 9L);
        //@ check !r && u.get(x) == 5L;
        r = u.weakCompareAndSet(x, 5L, 7L);
        //@ check u.get(x) == (r ? 7L : 5L);
    }

    public static void getAndUpdate(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5L);
        long r = u.getAndUpdate(x, v -> v / 2);
        //@ check r == 5L;
    }

    public static void getAndUpdate_null(AtomicLongFieldUpdater<Cell> u, Cell x) {
        boolean thrown = false;
        try {
            u.getAndUpdate(x, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void updateAndGet(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5L);
        long r = u.updateAndGet(x, v -> v / 2);
        //@ check r == u.get(x);
    }

    public static void updateAndGet_null(AtomicLongFieldUpdater<Cell> u, Cell x) {
        boolean thrown = false;
        try {
            u.updateAndGet(x, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void getAndAccumulate(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5L);
        long r = u.getAndAccumulate(x, 7L, (v, w) -> v > w ? v : w);
        //@ check r == 5L;
    }

    public static void getAndAccumulate_null(AtomicLongFieldUpdater<Cell> u, Cell x) {
        boolean thrown = false;
        try {
            u.getAndAccumulate(x, 7L, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void accumulateAndGet(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5L);
        long r = u.accumulateAndGet(x, 7L, (v, w) -> v > w ? v : w);
        //@ check r == u.get(x);
    }

    public static void accumulateAndGet_null(AtomicLongFieldUpdater<Cell> u, Cell x) {
        boolean thrown = false;
        try {
            u.accumulateAndGet(x, 7L, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void getAndIncrement(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5L);
        long r = u.getAndIncrement(x);
        //@ check r == 5 && u.get(x) == 6;
    }

    public static void getAndDecrement(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5L);
        long r = u.getAndDecrement(x);
        //@ check r == 5 && u.get(x) == 4;
    }

    public static void incrementAndGet(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5L);
        long r = u.incrementAndGet(x);
        //@ check r == 6 && u.get(x) == 6;
    }

    public static void decrementAndGet(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5L);
        long r = u.decrementAndGet(x);
        //@ check r == 4 && u.get(x) == 4;
    }

    public static void getAndAdd(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5L);
        long r = u.getAndAdd(x, -15);
        //@ check r == 5 && u.get(x) == -10;
    }

    public static void addAndGet(AtomicLongFieldUpdater<Cell> u, Cell x) {
        u.set(x, 5L);
        long r = u.addAndGet(x, -15);
        //@ check r == -10 && u.get(x) == -10;
    }
}
