// Qualified this and super (#1129): X.super.m() calls the supertype's m on the instance X.this, without dynamic dispatch
interface I {
    //@ ensures \result >= 1;
    default int m() { return 1; }
}

class A implements I {
    //@ also ensures \result == 3;
    public int m() { return 3; }

    //@ ensures \result >= 1;
    public int k1() { return I.super.m(); } // verifies

    //@ ensures \result == 3;
    public int k2() { return I.super.m(); } // fails: I.m is called, not A.m
}

class P {
    //@ ensures \result >= 5;
    public int m() { return 5; }
}

public class T extends P {
    public int f;

    //@ also ensures \result == 6;
    public int m() { return 6; }

    //@ ensures \result >= 5;
    public int s1() { return T.super.m(); } // verifies

    //@ ensures \result == 6;
    public int s2() { return T.super.m(); } // fails: P.m is called, not T.m

    //@ ensures \result == f;
    public int t1() { return T.this.f; } // verifies

    class Inner {
        public int f;

        //@ ensures \result >= 5;
        int i1() { return T.super.m(); } // verifies

        //@ ensures \result == 6;
        int i2() { return T.super.m(); } // fails: P.m is called, not T.m

        //@ ensures \result == T.this.f;
        int i3() { return T.this.f; } // verifies

        //@ ensures \result == f;
        int i4() { return Inner.this.f; } // verifies

        //@ ensures \result == T.this.f;
        int i5() { return Inner.this.f; } // fails: Inner.this is not the enclosing T
    }
}
