// Redundant tests of 'this' (#271): 'this' is never null, is fresh in a constructor and not fresh in a method.
public class A {
    public int f;
    public /*@ nullable */ A g;

    //@ assignable \nothing;
    public A() {
        f = 1;
        f += 2;
        int k = f;
    }

    //@ requires g != null;
    //@ requires f < 100;
    //@ assignable f, g.f;
    public void m() {
        f = f + 1;
        int k = this.f;
        this.f += 2;
        g.f = 3;
        n();
    }

    //@ assignable f;
    public void n() {}

    //@ requires f < 100;
    //@ assignable \nothing;
    public void bad() {
        f += 1; // ERROR: f is not assignable
    }

    // Two spec cases: neither precondition is assumed on its own, so their guards stay
    //@ requires f > 0;
    //@ assignable f;
    //@ also
    //@ requires f < 0;
    //@ assignable g;
    public void two() {
        if (f > 0) f = 1; else g = null;
    }

    // The second precondition is always false, so nothing is guarded by it
    //@ requires f > 0;
    //@ assignable f;
    //@ also
    //@ requires 1 < 0;
    //@ assignable g;
    public void three() {
        f = 1;
    }
}
