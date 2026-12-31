import java.util.concurrent.atomic.*;

public class TestAtomicMarkableReference {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct("v", true);
        getters();
        get();
        get_null();
        get_empty();
        set();
        compareAndSet();
        weakCompareAndSet();
        attemptMark();
        wrong_attemptMark();
        System.out.println("DONE");
    }

    public static void construct(Object v, boolean m) {
        AtomicMarkableReference<Object> a = new AtomicMarkableReference<Object>(v, m);
        //@ check a.getReference() == v && a.isMarked() == m;
        AtomicMarkableReference<Object> b = new AtomicMarkableReference<Object>(null, m);
        //@ check b.getReference() == null && b.isMarked() == m;
    }

    public static void getters() {
        AtomicMarkableReference<Object> a = new AtomicMarkableReference<Object>(Boolean.TRUE, true);
        Object r = a.getReference();
        boolean m = a.isMarked();
        //@ check r == Boolean.TRUE && m == true;
    }

    public static void get() {
        AtomicMarkableReference<Object> a = new AtomicMarkableReference<Object>(Boolean.TRUE, true);
        boolean[] h = { false, false };
        Object r = a.get(h);
        //@ check r == Boolean.TRUE && h[0] == true && h[1] == false;
    }

    public static void get_null() {
        boolean thrown = false;
        try {
            new AtomicMarkableReference<Object>(Boolean.TRUE, true).get(null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void get_empty() {
        boolean thrown = false;
        try {
            new AtomicMarkableReference<Object>(Boolean.TRUE, true).get(new boolean[0]);
        } catch (ArrayIndexOutOfBoundsException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void set() {
        AtomicMarkableReference<Object> a = new AtomicMarkableReference<Object>(Boolean.TRUE, true);
        a.set(Boolean.FALSE, false);
        //@ check a.getReference() == Boolean.FALSE && a.isMarked() == false;
        a.set(null, true);
        //@ check a.getReference() == null && a.isMarked() == true;
    }

    public static void compareAndSet() {
        AtomicMarkableReference<Object> a = new AtomicMarkableReference<Object>(Boolean.TRUE, true);
        boolean r = a.compareAndSet(Boolean.TRUE, Boolean.FALSE, true, false);
        //@ check r && a.getReference() == Boolean.FALSE && a.isMarked() == false;
        r = a.compareAndSet(Boolean.TRUE, Boolean.FALSE, false, true);
        //@ check !r && a.getReference() == Boolean.FALSE && a.isMarked() == false;
        r = a.compareAndSet(Boolean.FALSE, Boolean.TRUE, true, true);
        //@ check !r && a.getReference() == Boolean.FALSE && a.isMarked() == false;
    }

    public static void weakCompareAndSet() {
        AtomicMarkableReference<Object> a = new AtomicMarkableReference<Object>(Boolean.TRUE, true);
        boolean r = a.weakCompareAndSet(Boolean.FALSE, Boolean.TRUE, true, false);
        //@ check !r && a.getReference() == Boolean.TRUE && a.isMarked() == true;
        r = a.weakCompareAndSet(Boolean.TRUE, Boolean.FALSE, true, false);
        //@ check a.getReference() == (r ? Boolean.FALSE : Boolean.TRUE) && a.isMarked() == (r ? false : true);
    }

    public static void attemptMark() {
        AtomicMarkableReference<Object> a = new AtomicMarkableReference<Object>(Boolean.TRUE, true);
        boolean r = a.attemptMark(Boolean.FALSE, false);
        //@ check !r && a.getReference() == Boolean.TRUE && a.isMarked() == true;
        r = a.attemptMark(Boolean.TRUE, true);
        //@ check r && a.getReference() == Boolean.TRUE && a.isMarked() == true;
        r = a.attemptMark(Boolean.TRUE, false);
        //@ check a.getReference() == Boolean.TRUE && a.isMarked() == (r ? false : true);
    }

    public static void wrong_attemptMark() {
        AtomicMarkableReference<Object> a = new AtomicMarkableReference<Object>(Boolean.TRUE, true);
        boolean r = a.attemptMark(Boolean.TRUE, false);
        //@ check !r;
    }
}
