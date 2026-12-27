// Default frame clauses of an inline method: used to verify the method itself, but not at calls, which inline its body (#1404)
public class TestJava {
    public int f;
    public int g;

    //@ requires 0 <= x && x < 100;
    //@ pure inline
    public static int local(int x) {
        int r = x;
        r = r + 1;
        return r;
    }

    //@ requires x >= 0;
    //@ ensures \result > 0;
    //@ pure inline
    public static int branches(int x) {
        int r;
        if (x == 0) r = 1; else r = x;
        return r;
    }

    //@ pure inline
    public static int formal(int x) {
        x = 3;
        return x;
    }

    //@ pure inline
    public static int loop() {
        int r = 0;
        //@ loop_invariant 0 <= i && i <= 2;
        //@ loop_decreases 2 - i;
        for (int i = 0; i < 2; i++) { r = i; }
        return r;
    }

    //@ pure inline
    public static int fresh() {
        int[] a = new int[2];
        a[0] = 1;
        return a[0];
    }

    //@ pure inline
    public final int writesField() {
        f = 1; // ERROR
        return 0;
    }

    //@ inline
    public final void setf(int x) {
        f = x;
    }

    //@ requires g == 7;
    //@ assignable f;
    public void callsLocal() {
        int k = local(5);
        //@ check k == 6;
        //@ check g == 7;
    }

    // The default assignable \everything of setf is not checked here, and does not havoc g or f
    //@ requires g == 7;
    //@ assignable f;
    public void callsSetf() {
        setf(5);
        //@ check f == 5;
        //@ check g == 7;
    }

    //@ assignable g;
    public void callsSetfBad() {
        setf(5); // ERROR: f is assigned
    }
}
