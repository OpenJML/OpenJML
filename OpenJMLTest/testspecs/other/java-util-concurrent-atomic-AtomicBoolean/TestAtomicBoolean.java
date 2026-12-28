import java.util.concurrent.atomic.AtomicBoolean;
public class TestAtomicBoolean {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc();
        wrong_esc_1();
        wrong_esc_2();
        wrong_esc_3();
        setAndGet();
        wrong_setAndGet_1();
        wrong_setAndGet_2();
        wrong_setAndGet_3();
        wrong_setAndGet_4();
        compareAndSet();
        wrong_compareAndSet_1();
        wrong_compareAndSet_2();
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

    public static void wrong_esc_1() {
        AtomicBoolean a = new AtomicBoolean();
        //@ check a.get();
    }

    public static void wrong_esc_2() {
        AtomicBoolean b = new AtomicBoolean(true);
        //@ check !b.get();
    }

    public static void wrong_esc_3() {
        AtomicBoolean b = new AtomicBoolean(true);
        boolean r = b.compareAndSet(true, false); // needs value == 1, not just get()
        //@ check !r;
    }

    public static void wrong_setAndGet_1() {
        AtomicBoolean a = new AtomicBoolean(false);
        a.set(true);
        //@ check !a.get();
    }

    public static void wrong_setAndGet_2() {
        AtomicBoolean a = new AtomicBoolean(false);
        a.set(true);
        a.lazySet(false);
        //@ check a.get();
    }

    public static void wrong_setAndGet_3() {
        AtomicBoolean a = new AtomicBoolean(false);
        a.set(true);
        a.lazySet(false);
        boolean r = a.getAndSet(true);
        //@ check !(!r && a.get());
    }

    public static void wrong_setAndGet_4() {
        AtomicBoolean a = new AtomicBoolean(false);
        a.set(true);
        a.lazySet(false);
        boolean r = a.getAndSet(true);
        r = a.getAndSet(true);
        //@ check !(r && a.get());
    }

    public static void wrong_compareAndSet_1() {
        AtomicBoolean a = new AtomicBoolean(false);
        boolean r = a.compareAndSet(false, true);
        //@ check !(r && a.get());
    }

    public static void wrong_compareAndSet_2() {
        AtomicBoolean a = new AtomicBoolean(false);
        boolean r = a.compareAndSet(false, true);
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
