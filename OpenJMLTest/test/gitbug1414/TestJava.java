// Several frame clauses of one kind are one clause with the intersection of their frames (#1414)
public class TestJava {
    public int f, g, h;

    //@ requires true;
    //@ assignable \everything;
    //@ assignable \everything;
    public void everything() { f = 1; }

    //@ requires true;
    //@ assignable \everything;
    //@ assignable f;
    public void everythingAndF() { f = 1; }

    //@ requires true;
    //@ assignable f;
    //@ assignable f, g;
    //@ assignable h, f;
    public void inAll() { f = 1; }

    //@ requires true;
    //@ assignable f;
    //@ assignable f, g;
    public void inSecond() { g = 1; } // ERROR

    //@ requires true;
    //@ assignable f, g;
    //@ assignable f;
    public void inFirst() { g = 1; } // ERROR

    //@ requires true;
    //@ assignable f;
    //@ assignable g;
    public void disjoint() { f = 1; } // ERROR

    //@ requires true;
    //@ assignable f;
    //@ assignable f;
    public void local() { int k = 0; k = 1; }

    //@ requires a.length == 10;
    //@ assignable a[0..5];
    //@ assignable a[3..8];
    public void ranges(int[] a) { a[4] = 1; }

    //@ requires a.length == 10;
    //@ assignable a[0..5];
    //@ assignable a[3..8];
    public void rangesBad(int[] a) { a[2] = 1; } // ERROR

    //@ requires true;
    //@ accessible f;
    //@ accessible f, g;
    public int readBoth() { return f; }

    //@ requires true;
    //@ accessible f;
    //@ accessible f, g;
    public int readSecond() { return g; } // ERROR

    //@ requires true;
    public void loopOK() {
        //@ loop_invariant 0 <= i <= 3;
        //@ loop_writes i, f;
        //@ loop_writes i, f, g;
        for (int i = 0; i < 3; i++) { f = i; }
    }

    //@ requires true;
    public void loopSecond() {
        //@ loop_invariant 0 <= i <= 3;
        //@ loop_writes i, f;
        //@ loop_writes i, f, g;
        for (int i = 0; i < 3; i++) { g = i; } // ERROR
    }

    //@ requires true;
    public void loopFirst() {
        //@ loop_invariant 0 <= i <= 3;
        //@ loop_writes i, f, g;
        //@ loop_writes i, f;
        for (int i = 0; i < 3; i++) { g = i; } // ERROR
    }

    // The loop variable may be omitted from any of the clauses
    //@ requires true;
    public void loopVariable() {
        //@ loop_invariant 0 <= i <= 3;
        //@ loop_writes i, f;
        //@ loop_writes f, g;
        for (int i = 0; i < 3; i++) { f = i; }
    }

    //@ requires true;
    public void loopWhile() {
        int i = 0;
        //@ loop_invariant 0 <= i <= 3;
        //@ loop_writes i, f;
        //@ loop_writes i, g;
        while (i < 3) { i++; }
    }

    //@ requires true;
    //@ assignable f, g;
    //@ assignable f;
    public void callee() { f = 1; }

    //@ requires true;
    //@ assignable f;
    public void callerFrame() { callee(); }

    //@ requires g == 5;
    //@ assignable f, g;
    public void callerHavoc() {
        callee();
        //@ assert g == 5;
        //@ assert f == 5; // ERROR - f is in both clauses
    }
}
