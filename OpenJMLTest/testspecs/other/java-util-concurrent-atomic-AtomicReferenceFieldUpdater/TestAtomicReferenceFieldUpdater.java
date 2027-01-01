import java.util.concurrent.atomic.*;

public class TestAtomicReferenceFieldUpdater {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        newUpdater();
        newUpdater_none();
        set(AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "v"), new Cell());
        lazySet(AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "v"), new Cell());
        get(AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "v"), new Cell());
        getAndSet(AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "v"), new Cell());
        compareAndSet(AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "v"), new Cell());
        weakCompareAndSet(AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "v"), new Cell());
        getAndUpdate(AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "v"), new Cell());
        getAndUpdate_null(AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "v"), new Cell());
        updateAndGet(AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "v"), new Cell());
        updateAndGet_null(AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "v"), new Cell());
        getAndAccumulate(AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "v"), new Cell());
        getAndAccumulate_null(AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "v"), new Cell());
        accumulateAndGet(AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "v"), new Cell());
        accumulateAndGet_null(AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "v"), new Cell());
        System.out.println("DONE");
    }

    static class Cell {
        volatile /*@ nullable */ Object v;
        volatile /*@ nullable */ Object w;
    }

    public static void newUpdater() {
        AtomicReferenceFieldUpdater<Cell, Object> u = AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "v");
        //@ check u != null;
    }

    public static void newUpdater_none() {
        boolean thrown = false;
        try {
            AtomicReferenceFieldUpdater.newUpdater(Cell.class, Object.class, "none");
        } catch (RuntimeException e) {
            thrown = true;
        }
        // The specification does not say that there must be an exception
        int k = thrown ? 1 : 0;
        //@ check k == 0 || k == 1;
    }

    public static void set(AtomicReferenceFieldUpdater<Cell, Object> u, Cell x) {
        u.set(x, Boolean.FALSE);
        //@ check u.get(x) == Boolean.FALSE;
    }

    public static void lazySet(AtomicReferenceFieldUpdater<Cell, Object> u, Cell x) {
        u.lazySet(x, Boolean.FALSE);
        //@ check u.get(x) == Boolean.FALSE;
    }

    public static void get(AtomicReferenceFieldUpdater<Cell, Object> u, Cell x) {
        u.set(x, Boolean.TRUE);
        /*@ nullable */ Object r = u.get(x);
        //@ check r == Boolean.TRUE;
    }

    public static void getAndSet(AtomicReferenceFieldUpdater<Cell, Object> u, Cell x) {
        u.set(x, Boolean.TRUE);
        /*@ nullable */ Object r = u.getAndSet(x, Boolean.FALSE);
        //@ check r == Boolean.TRUE && u.get(x) == Boolean.FALSE;
    }

    public static void compareAndSet(AtomicReferenceFieldUpdater<Cell, Object> u, Cell x) {
        u.set(x, Boolean.TRUE);
        boolean r = u.compareAndSet(x, Boolean.TRUE, Boolean.FALSE);
        //@ check r && u.get(x) == Boolean.FALSE;
        r = u.compareAndSet(x, Boolean.TRUE, null);
        //@ check !r && u.get(x) == Boolean.FALSE;
    }

    public static void weakCompareAndSet(AtomicReferenceFieldUpdater<Cell, Object> u, Cell x) {
        u.set(x, Boolean.TRUE);
        boolean r = u.weakCompareAndSet(x, Boolean.FALSE, null);
        //@ check !r && u.get(x) == Boolean.TRUE;
        r = u.weakCompareAndSet(x, Boolean.TRUE, Boolean.FALSE);
        //@ check u.get(x) == (r ? Boolean.FALSE : Boolean.TRUE);
    }

    public static void getAndUpdate(AtomicReferenceFieldUpdater<Cell, Object> u, Cell x) {
        u.set(x, Boolean.TRUE);
        /*@ nullable */ Object r = u.getAndUpdate(x, v -> v);
        //@ check r == Boolean.TRUE;
    }

    public static void getAndUpdate_null(AtomicReferenceFieldUpdater<Cell, Object> u, Cell x) {
        boolean thrown = false;
        try {
            u.getAndUpdate(x, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void updateAndGet(AtomicReferenceFieldUpdater<Cell, Object> u, Cell x) {
        u.set(x, Boolean.TRUE);
        /*@ nullable */ Object r = u.updateAndGet(x, v -> v);
        //@ check r == u.get(x);
    }

    public static void updateAndGet_null(AtomicReferenceFieldUpdater<Cell, Object> u, Cell x) {
        boolean thrown = false;
        try {
            u.updateAndGet(x, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void getAndAccumulate(AtomicReferenceFieldUpdater<Cell, Object> u, Cell x) {
        u.set(x, Boolean.TRUE);
        /*@ nullable */ Object r = u.getAndAccumulate(x, Boolean.FALSE, (v, w) -> w);
        //@ check r == Boolean.TRUE;
    }

    public static void getAndAccumulate_null(AtomicReferenceFieldUpdater<Cell, Object> u, Cell x) {
        boolean thrown = false;
        try {
            u.getAndAccumulate(x, Boolean.FALSE, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void accumulateAndGet(AtomicReferenceFieldUpdater<Cell, Object> u, Cell x) {
        u.set(x, Boolean.TRUE);
        /*@ nullable */ Object r = u.accumulateAndGet(x, Boolean.FALSE, (v, w) -> w);
        //@ check r == u.get(x);
    }

    public static void accumulateAndGet_null(AtomicReferenceFieldUpdater<Cell, Object> u, Cell x) {
        boolean thrown = false;
        try {
            u.accumulateAndGet(x, Boolean.FALSE, null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }
}
