// \lockset.contains and \lockset[] in RAC use Thread.holdsLock (#117)
public class A {
    final Object lock = new Object();

    //@ requires !\lockset.contains(o);
    void notHeld(Object o) {}

    void block() {
        synchronized (lock) {
            //@ assert \lockset.contains(lock);
            //@ assert \lockset[lock];
            //@ assert !\lockset.contains(this);
            //@ assert !\lockset.contains(null);
            notHeld(lock); // precondition fails
        }
        //@ assert \lockset.contains(lock); // fails
        System.out.println("block done");
    }

    synchronized void method() {
        //@ assert \lockset.contains(this);
        System.out.println("method done");
    }

    // Other uses of \lockset are not checked
    void other() {
        //@ assert \lockset.isEmpty();
        //@ assert \max(\lockset) == null;
    }

    public static void main(String[] args) {
        A a = new A();
        a.block();
        a.method();
        a.other();
        System.out.println("END");
    }
}
