import java.util.concurrent.locks.AbstractQueuedSynchronizer;

public class TestAbstractQueuedSynchronizer {

    static class Sync extends AbstractQueuedSynchronizer {
        //@ normal_behavior
        //-RAC@   ensures state == 0;
        //@ pure
        Sync() { }

        void initial() {
            Sync s = new Sync();
            int i = s.getState();
            //@ check i == 0;
        }

        void set() {
            setState(5);
            int i = getState();
            //@ check i == 5;
        }

        void compareAndSet() {
            setState(5);
            boolean b = compareAndSetState(4, 7);
            int i = getState();
            //@ check !b && i == 5;
            b = compareAndSetState(5, 7);
            i = getState();
            //@ check b ? i == 7 : i == 5;
        }

        void wrong_set() {
            setState(5);
            int i = getState();
            //@ check i == 6;
        }

        void wrong_compareAndSet() {
            setState(5);
            boolean b = compareAndSetState(5, 7);
            int i = getState();
            //@ check i == 5;
        }
    }

    public static void main(String... args) {
        Sync s = new Sync();
        s.initial();
        s.set();
        s.compareAndSet();
        s.wrong_set();
        s.wrong_compareAndSet();
        System.out.println("DONE");
    }
}
