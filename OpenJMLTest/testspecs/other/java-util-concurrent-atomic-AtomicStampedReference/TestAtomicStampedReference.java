import java.util.concurrent.atomic.*;

public class TestAtomicStampedReference {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct("v", 3);
        getters();
        get();
        get_null();
        get_empty();
        set();
        compareAndSet();
        weakCompareAndSet();
        attemptStamp();
        wrong_attemptStamp();
        System.out.println("DONE");
    }

    public static void construct(Object v, int m) {
        AtomicStampedReference<Object> a = new AtomicStampedReference<Object>(v, m);
        //@ check a.getReference() == v && a.getStamp() == m;
        AtomicStampedReference<Object> b = new AtomicStampedReference<Object>(null, m);
        //@ check b.getReference() == null && b.getStamp() == m;
    }

    public static void getters() {
        AtomicStampedReference<Object> a = new AtomicStampedReference<Object>(Boolean.TRUE, 3);
        Object r = a.getReference();
        int m = a.getStamp();
        //@ check r == Boolean.TRUE && m == 3;
    }

    public static void get() {
        AtomicStampedReference<Object> a = new AtomicStampedReference<Object>(Boolean.TRUE, 3);
        int[] h = { 4, 4 };
        Object r = a.get(h);
        //@ check r == Boolean.TRUE && h[0] == 3 && h[1] == 4;
    }

    public static void get_null() {
        boolean thrown = false;
        try {
            new AtomicStampedReference<Object>(Boolean.TRUE, 3).get(null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void get_empty() {
        boolean thrown = false;
        try {
            new AtomicStampedReference<Object>(Boolean.TRUE, 3).get(new int[0]);
        } catch (ArrayIndexOutOfBoundsException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void set() {
        AtomicStampedReference<Object> a = new AtomicStampedReference<Object>(Boolean.TRUE, 3);
        a.set(Boolean.FALSE, 4);
        //@ check a.getReference() == Boolean.FALSE && a.getStamp() == 4;
        a.set(null, 3);
        //@ check a.getReference() == null && a.getStamp() == 3;
    }

    public static void compareAndSet() {
        AtomicStampedReference<Object> a = new AtomicStampedReference<Object>(Boolean.TRUE, 3);
        boolean r = a.compareAndSet(Boolean.TRUE, Boolean.FALSE, 3, 4);
        //@ check r && a.getReference() == Boolean.FALSE && a.getStamp() == 4;
        r = a.compareAndSet(Boolean.TRUE, Boolean.FALSE, 4, 3);
        //@ check !r && a.getReference() == Boolean.FALSE && a.getStamp() == 4;
        r = a.compareAndSet(Boolean.FALSE, Boolean.TRUE, 3, 3);
        //@ check !r && a.getReference() == Boolean.FALSE && a.getStamp() == 4;
    }

    public static void weakCompareAndSet() {
        AtomicStampedReference<Object> a = new AtomicStampedReference<Object>(Boolean.TRUE, 3);
        boolean r = a.weakCompareAndSet(Boolean.FALSE, Boolean.TRUE, 3, 4);
        //@ check !r && a.getReference() == Boolean.TRUE && a.getStamp() == 3;
        r = a.weakCompareAndSet(Boolean.TRUE, Boolean.FALSE, 3, 4);
        //@ check a.getReference() == (r ? Boolean.FALSE : Boolean.TRUE) && a.getStamp() == (r ? 4 : 3);
    }

    public static void attemptStamp() {
        AtomicStampedReference<Object> a = new AtomicStampedReference<Object>(Boolean.TRUE, 3);
        boolean r = a.attemptStamp(Boolean.FALSE, 4);
        //@ check !r && a.getReference() == Boolean.TRUE && a.getStamp() == 3;
        r = a.attemptStamp(Boolean.TRUE, 3);
        //@ check r && a.getReference() == Boolean.TRUE && a.getStamp() == 3;
        r = a.attemptStamp(Boolean.TRUE, 4);
        //@ check a.getReference() == Boolean.TRUE && a.getStamp() == (r ? 4 : 3);
    }

    public static void wrong_attemptStamp() {
        AtomicStampedReference<Object> a = new AtomicStampedReference<Object>(Boolean.TRUE, 3);
        boolean r = a.attemptStamp(Boolean.TRUE, 4);
        //@ check !r;
    }
}
