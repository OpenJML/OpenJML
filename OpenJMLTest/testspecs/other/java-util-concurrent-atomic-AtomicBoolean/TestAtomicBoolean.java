import java.util.concurrent.atomic.AtomicBoolean;
public class TestAtomicBoolean {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc();
        wrong_esc();
        setAndGet();
        wrong_setAndGet();
        compareAndSet();
        wrong_compareAndSet();
        string();
        wrong_string();
        System.out.println("DONE");
    }

    public static void esc() {
        AtomicBoolean a = new AtomicBoolean();
        //@ check !a.get();
        AtomicBoolean b = new AtomicBoolean(true);
        //@ check b.get();
        boolean r = b.compareAndSet(true, false); // needs value == 1, not just get()
        //@ check r;
    }

    public static void setAndGet() {
        AtomicBoolean a = new AtomicBoolean(false);
        a.set(true);
        //@ check a.get();
        // FIXME - lazySet is not fully modeled: the specs treat it as set(); its weaker
        //         memory-ordering guarantees toward other threads are not modeled
        a.lazySet(false);
        //@ check !a.get();
        boolean r = a.getAndSet(true);
        //@ check !r && a.get();
        r = a.getAndSet(true);
        //@ check r && a.get();
    }

    public static void compareAndSet() {
        AtomicBoolean a = new AtomicBoolean(false);
        boolean r = a.compareAndSet(false, true);
        //@ check r && a.get();
        r = a.compareAndSet(false, true);
        //@ check !r && a.get();
    }

    public static void string() {
        AtomicBoolean a = new AtomicBoolean(true);
        // FIXME - toString is not fully modeled: the specs do not say what string it returns
        String s = a.toString();
        //@ check s != null;
    }

    public static void wrong_esc() {
        AtomicBoolean a = new AtomicBoolean();
        //@ check a.get();
        AtomicBoolean b = new AtomicBoolean(true);
        //@ check !b.get();
        boolean r = b.compareAndSet(true, false); // needs value == 1, not just get()
        //@ check !r;
    }

    public static void wrong_setAndGet() {
        AtomicBoolean a = new AtomicBoolean(false);
        a.set(true);
        //@ check !a.get();
        // FIXME - lazySet is not fully modeled: the specs treat it as set(); its weaker
        //         memory-ordering guarantees toward other threads are not modeled
        a.lazySet(false);
        //@ check a.get();
        boolean r = a.getAndSet(true);
        //@ check !(!r && a.get());
        r = a.getAndSet(true);
        //@ check !(r && a.get());
    }

    public static void wrong_compareAndSet() {
        AtomicBoolean a = new AtomicBoolean(false);
        boolean r = a.compareAndSet(false, true);
        //@ check !(r && a.get());
        r = a.compareAndSet(false, true);
        //@ check !(!r && a.get());
    }

    public static void wrong_string() {
        AtomicBoolean a = new AtomicBoolean(true);
        // FIXME - toString is not fully modeled: the specs do not say what string it returns
        String s = a.toString();
        //@ check s == null;
    }
}
