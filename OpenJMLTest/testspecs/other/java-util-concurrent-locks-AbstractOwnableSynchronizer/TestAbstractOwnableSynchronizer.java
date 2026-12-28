import java.util.concurrent.locks.AbstractOwnableSynchronizer;

public class TestAbstractOwnableSynchronizer {

    static class Sync extends AbstractOwnableSynchronizer {
        //@ normal_behavior
        //-RAC@   ensures exclusiveOwnerThread == null;
        //@ pure
        Sync() { }

        void initial() {
            Sync s = new Sync();
            /*@ nullable */ Thread t = s.getExclusiveOwnerThread();
            //@ check t == null;
        }

        void set(Thread t) {
            setExclusiveOwnerThread(t);
            /*@ nullable */ Thread u = getExclusiveOwnerThread();
            //@ check u == t;
            setExclusiveOwnerThread(null);
            u = getExclusiveOwnerThread();
            //@ check u == null;
        }

        void wrong_set(Thread t) {
            setExclusiveOwnerThread(t);
            /*@ nullable */ Thread u = getExclusiveOwnerThread();
            //@ check u == null;
        }
    }

    public static void main(String... args) {
        Sync s = new Sync();
        s.initial();
        s.set(Thread.currentThread());
        s.wrong_set(Thread.currentThread());
        System.out.println("DONE");
    }
}
