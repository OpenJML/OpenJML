import java.util.concurrent.locks.*;

public class TestLockSupport {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        all(new Thread());
        getBlocker_null();
        System.out.println("DONE");
    }

    public static void all(Thread t) {
        LockSupport.unpark(null);
        LockSupport.unpark(t);
        LockSupport.setCurrentBlocker(null);
        LockSupport.parkNanos(1L);
        LockSupport.parkNanos("b", 1L);
        LockSupport.parkNanos(null, 1L);
        LockSupport.parkUntil(1L);
        LockSupport.parkUntil("b", 1L);
        /*@ nullable */ Object o = LockSupport.getBlocker(t);
        int k = 1;
        //@ check k == 1;
    }

    public static void getBlocker_null() {
        boolean thrown = false;
        try { LockSupport.getBlocker(null); } catch (NullPointerException e) { thrown = true; }
        //@ check thrown;
    }
}
