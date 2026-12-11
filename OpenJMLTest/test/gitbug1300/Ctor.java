// In a constructor, a final field of the object under construction is heap: assigning it ends the frame of a
// method that reads it, even one with 'reads \nothing' (#1300)
public class Ctor {
    final int fv;
    int nf;

    //@ normal_behavior
    //@   reads \nothing;
    //@ pure helper
    int get() { return fv; }

    //@ normal_behavior
    //@   reads \nothing;
    //@   ensures \result == fv;
    //@ pure helper
    int getE() { return fv; }

    Ctor() {
        int a = get();
        fv = a == 1 ? 2 : 1;
        int b = get();
        //@ assert a == b; // ERROR - false at run time
    }

    Ctor(int k) {
        int a = getE();
        fv = a == 1 ? 2 : 1;
        int b = getE();
        //@ assert b == fv; // OK
        //@ assert false; // ERROR - the path must not be infeasible
    }

    Ctor(boolean z) {
        fv = 3;
        int a = get();
        nf = 4;
        int b = get();
        //@ assert a == b; // OK - only a non-final field was written between the calls
    }

    //@ requires c != null;
    static void client(Ctor c) {
        int a = c.get();
        c.nf = 5;
        int b = c.get();
        //@ assert a == b; // OK - outside the constructor a final field is not heap
    }
}
