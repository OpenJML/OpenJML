// An untranslatable frame clause of a callee is treated as \everything (#1228)
public abstract class TestJava {
    public final int[] a = new int[2];

    //@ public normal_behavior
    //@   requires a.length == 2;
    //@   assigns a[(int)(((\bigint)k) & 1)];
    public abstract void m(int k);

    //@ public normal_behavior
    //@   requires a.length == 2;
    //@   assigns a[1];
    public abstract void m1();

    //@ public normal_behavior
    //@   requires a.length == 2;
    //@   reads a[0];
    //@   ensures \result == a[0];
    //@ pure
    public int g() { return a[0]; }

    //@ public normal_behavior
    //@   requires a.length == 2;
    //@   reads a[(int)(((\bigint)k) & 1)];
    //@ pure
    public abstract int h(int k);

    //@ requires a.length == 2 && a[0] == 1;
    public void assignsField() {
        m(0);
        //@ assert a[0] == 1; // fails: m may assign anything
    }

    //@ requires a.length == 2 && a[0] == 1;
    public void assignsPure() {
        int b = g();
        m(0);
        //@ assert g() == b; // fails
    }

    //@ requires a.length == 2;
    public void assignsLocal() {
        int x = 3;
        m(0);
        //@ assert x == 3; // verifies: the caller is still checked
    }

    //@ requires a.length == 2;
    //@ assigns \nothing;
    public void callerFrame() {
        m(0); // fails: m may assign anything
    }

    //@ requires a.length == 2;
    public void reads() {
        int b = h(0);
        m1();
        //@ assert h(0) == b; // fails: h may read anything
    }
}
