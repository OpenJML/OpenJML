// #1384: after a switch, a pure method's value is unchanged from before the switch only on the paths through
// cases that leave its reads set alone.
public class SwitchJoin {
    public int f;
    public int g;

    //@ reads this.f;
    //@ ensures \result == f;
    //@ pure
    public int p() { return f; }

    //@ requires f == 0;
    public void colon(int k) {
        int a = p();
        switch (k) {
            case 1: f = 1; break;
            case 2: g = 2; break;
            default: g = 3; break;
        }
        int b = p();
        //@ assert a == b; // ERROR: false when k == 1
    }

    //@ requires f == 0;
    public void colonOK(int k) {
        int a = p();
        switch (k) {
            case 1: f = 1; break;
            case 2: g = 2; break;
            default: g = 3; break;
        }
        int b = p();
        //@ assert k != 1 ==> a == b;
    }

    //@ requires f == 0;
    public void arrow(int k) {
        int a = p();
        switch (k) {
            case 1 -> f = 1;
            default -> g = 2;
        }
        int b = p();
        //@ assert a == b; // ERROR: false when k == 1
    }

    //@ requires f == 0;
    public void expression(int k) {
        int a = p();
        int c = switch (k) {
            case 1 -> { f = 1; yield 0; }
            default -> { g = 2; yield 0; }
        };
        int b = p();
        //@ assert a == b; // ERROR: false when k == 1
    }

    //@ requires f == 0;
    public void fallThrough(int k) {
        int a = p();
        switch (k) {
            case 1: g = 1;
            case 2: f = 2; break;
            default: g = 3; break;
        }
        int b = p();
        //@ assert a == b; // ERROR: false when k == 1 or k == 2
    }

    //@ requires f == 0;
    public void fallThroughOK(int k) {
        int a = p();
        switch (k) {
            case 1: g = 1;
            case 2: f = 2; break;
            default: g = 3; break;
        }
        int b = p();
        //@ assert k != 1 && k != 2 ==> a == b;
    }

    //@ requires f == 0;
    public void noDefault(int k) {
        int a = p();
        switch (k) {
            case 1: f = 1; break;
            case 2: g = 2; break;
        }
        int b = p();
        //@ assert a == b; // ERROR: false when k == 1
    }

    //@ requires f == 0;
    public void noDefaultOK(int k) {
        int a = p();
        switch (k) {
            case 1: f = 1; break;
            case 2: g = 2; break;
        }
        int b = p();
        //@ assert k != 1 ==> a == b;
    }

    // Falling through from a case that writes f into one that does not: the path is not unchanged
    //@ requires f == 0;
    public void fallThroughDisjoint(int k) {
        int a = p();
        switch (k) {
            case 1: f = 1;
            case 2: g = 2; break;
            default: g = 3; break;
        }
        int b = p();
        //@ assert a == b; // ERROR: false when k == 1
    }

    //@ requires f == 0;
    public void fallThroughDisjointOK(int k) {
        int a = p();
        switch (k) {
            case 1: f = 1;
            case 2: g = 2; break;
            default: g = 3; break;
        }
        int b = p();
        //@ assert k != 1 ==> a == b;
    }

    // An arrow case does not fall through into the next case
    public void arrowValue(int k) {
        switch (k) {
            case 1 -> g = 1;
            default -> g = 2;
        }
        //@ assert k == 1 ==> g == 1;
    }

    public void arrowBlockValue(int k) {
        int x;
        switch (k) {
            case 1 -> { x = 1; }
            case 2 -> throw new RuntimeException();
            default -> { x = 2; }
        }
        //@ assert k == 1 ==> x == 1;
        //@ assert k != 1 ==> x == 2;
    }

    public void arrowValueWrong(int k) {
        switch (k) {
            case 1 -> g = 1;
            default -> g = 2;
        }
        //@ assert k == 1 ==> g == 2; // ERROR: false
    }
}
