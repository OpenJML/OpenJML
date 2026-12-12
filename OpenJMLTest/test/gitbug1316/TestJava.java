// An untranslatable reads or assigns clause of the method being checked is treated as \everything (#1316)
public abstract class TestJava {
    public int[] a = new int[2];

    //@ public normal_behavior
    //@   requires a.length == 2;
    //@   reads a[(int)(((\bigint)k) & 1)];
    //@ pure
    public abstract int h(int k);

    //@ public normal_behavior
    //@   requires a.length == 2;
    //@   reads a[(int)(((\bigint)k) & 1)];
    //@   ensures \result == a[0];
    //@ pure
    public int hh(int k) { return a[0]; } // verifies: the read is within \everything

    //@ public normal_behavior
    //@   requires a.length == 2;
    //@   assigns a[(int)(((\bigint)k) & 1)];
    //@   ensures a[0] == 5;
    public void m(int k) { a[0] = 5; } // verifies: the assignment is within \everything
}
