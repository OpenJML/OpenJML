// \lockset, \max and the lock-order operators in ESC (#117)
public class A {

    // A synchronized block adds its lock for the block only
    public void block(Object o) {
        synchronized (o) {
            //@ assert \lockset.contains(o);
            //@ assert \lockset[o];
            //@ assert \old(\lockset).contains(o); // ERROR - o need not be held on entry
        }
        //@ assert \lockset == \old(\lockset);
    }

    // Nested blocks; each exit restores the enclosing value
    //@ requires \lockset.isEmpty();
    public void nested(Object o, Object p) {
        synchronized (o) {
            synchronized (p) {
                //@ assert \lockset.contains(o) && \lockset.contains(p);
            }
            //@ assert \lockset.contains(o);
            //@ assert !\lockset.contains(p); // ERROR - p may be o
        }
        //@ assert \lockset.isEmpty();
    }

    // A synchronized method holds its receiver in the body, but not in its specification
    //@ ensures !\lockset.contains(this); // ERROR - the caller may hold this
    public synchronized void syncMethod() {
        //@ assert \lockset.contains(this);
    }

    //@ requires \lockset.isEmpty();
    //@ ensures \lockset.isEmpty();
    public synchronized void syncMethod2() {
        //@ assert \lockset.contains(this);
    }

    // A static synchronized method holds the class object
    public static synchronized void staticSync() {
        //@ assert \lockset.contains(A.class);
    }

    // An exception leaving a synchronized block releases the lock
    //@ requires \lockset.isEmpty();
    public void exception(Object o) {
        try {
            synchronized (o) {
                throw new RuntimeException();
            }
        } catch (RuntimeException e) {
            //@ assert \lockset.isEmpty();
        }
    }

    // A call leaves the caller's \lockset unchanged
    //@ requires \lockset.contains(o);
    //@ ensures \lockset == \old(\lockset);
    public void callee(Object o) {}

    //@ requires \lockset.isEmpty();
    public void caller(Object o) {
        synchronized (o) {
            callee(o);
            //@ assert \lockset.contains(o);
        }
        //@ assert \lockset.isEmpty();
        callee(o); // ERROR - precondition: o is not held
    }

    // \max of an empty set is null; of a single lock, that lock
    //@ requires \lockset.isEmpty();
    public void max(Object o) {
        //@ assert \max(\lockset) == null;
        synchronized (o) {
            //@ assert \max(\lockset) == o;
        }
    }

    // With two locks, \max is the greater; without an order it is unspecified, but still a function of the set
    //@ requires \lockset.isEmpty();
    //@ requires a != b;
    public void max2(Object a, Object b) {
        synchronized (a) {
            synchronized (b) {
                //@ assert a <# b ==> \max(\lockset) == b;
                //@ assert \max(\lockset) != null; // ERROR - a and b need not be ordered
            }
        }
    }

    //@ requires \lockset.isEmpty();
    //@ requires a != b;
    public void max3(Object a, Object b) {
        synchronized (a) {
            synchronized (b) {
                //@ assert \max(\lockset) == null; // ERROR - unspecified, not null
            }
        }
    }

    //@ requires a != b;
    public void max4(Object a, Object b) {
        synchronized (a) {
            synchronized (b) {
                //@ assert \max(\lockset) == \max(\lockset);
            }
        }
    }

    // <# is a strict partial order
    //@ requires a != null && b != null && c != null;
    public void order(Object a, Object b, Object c) {
        //@ assert !(a <# a);
        //@ assert a <#= a;
        //@ assert a <# b ==> !(b <# a);
        //@ assert (a <# b && b <# c) ==> a <# c;
        //@ assert a <# b; // ERROR - not known
    }

    // The operands of <# must not be null
    public void orderNull(/*@ nullable */ Object a) {
        //@ assert a <# this || true; // ERROR - a may be null
    }

    // A return or break from a synchronized block releases its lock before the postconditions
    //@ requires \lockset.isEmpty();
    //@ ensures \lockset.isEmpty();
    public int exits(Object o, boolean b) {
        synchronized (o) {
            if (b) return 1;
            while (true) {
                synchronized (this) { if (!b) break; }
            }
        }
        return 0;
    }

    // An exception from a synchronized method: the signals clause is outside the lock
    //@ requires \lockset.isEmpty();
    //@ signals (RuntimeException e) \lockset.isEmpty();
    public synchronized void syncThrows() {
        throw new RuntimeException();
    }
}
