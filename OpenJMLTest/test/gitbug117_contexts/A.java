// \lockset is a mutable global value outside the heap: outside method specifications and the
// statements of a method body it is not implemented (#117, #1308)
public abstract class A {
    //@ public model boolean held;
    public Object lock = new Object(); //@ in held;

    //@ public invariant !\lockset.contains(lock);
    //@ public constraint \lockset == \old(\lockset);

    //@ public represents held = \lockset.contains(lock);

    // A pure method whose specification reads \lockset
    //@ public normal_behavior
    //@   ensures \result == \lockset.contains(o);
    //@ pure
    public abstract boolean holds(Object o);

    // A model method whose body reads \lockset
    //@ public model pure boolean heldM(Object o) { return \lockset.contains(o); }

    //@ requires !\lockset.contains(o);
    public void client(Object o) {
        synchronized (o) {
            //@ assert holds(o); // ERROR - the postcondition of holds is not used
            //@ assert heldM(o); // ERROR - the axioms for heldM are not used
            //@ assert \lockset.contains(o);
            //@ assert held; // ERROR - the represents clause is not used
        }
    }
}
