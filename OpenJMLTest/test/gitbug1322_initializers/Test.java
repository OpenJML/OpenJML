// The field initializers and initializer blocks of an anonymous class are checked (#1322): as part of the code that
// creates the object, or, if that code is not translated (enum constants, lambdas), by proving its constructor.
import java.util.function.Supplier;

public class Test {
    int count = 0;

    // Methods with names ending in OK must verify; every other one, and the enum constant A, must have an error

    void divide() { Object o = new Object() { int z = 0; int w = 1/z; }; }

    void divideOK(int p) { if (p > 0) { Object o = new Object() { int w = 1/p; }; } }  // uses p > 0

    void block() { Object o = new Object() { int k = 3; { //@ assert k == 4;
    } }; }

    void blockOK() { Object o = new Object() { int k = 3; { //@ assert k == 3;
        k = 4; } int m = k; { //@ assert m == 4;
    } }; }

    void defaultOK() { Object o = new Object() { int k; { //@ assert k == 0;
    } }; }

    void finalOK(int i) { Object o = new Object() { final int k = 3; final int j; { j = i; //@ assert j == i && k == 3;
    } }; }

    void finalField(int i) { Object o = new Object() { final int j; { j = i; //@ assert j != i;
    } }; }

    //@ requires count < 100;
    //@ assignable \nothing;
    void frame() { Object o = new Object() { { count++; } }; }

    //@ requires count < 100;
    //@ assignable count;
    //@ ensures count == \old(count) + 1;
    void frameOK() { Object o = new Object() { { count++; } }; }

    void invariant() { Object o = new Object() { int k = 3; //@ invariant k > 3;
    }; }

    void invariantOK() { Object o = new Object() { int k = 3; //@ invariant k == 3;
    }; }

    interface Positive {
        //@ public initially val() > 0;
        //@ public normal_behavior
        //@ pure helper
        int val();
    }

    void initial() { Object o = new Positive() { public int k = 0;
        //@ also public normal_behavior ensures \result == k; pure helper
        public int val() { return k; } }; }

    void initialOK() { Object o = new Positive() { public int k = 1;
        //@ also public normal_behavior ensures \result == k; pure helper
        public int val() { return k; } }; }

    void ownInitially() { Object o = new Object() { int k = 1; //@ initially k == 2;
    }; }

    void ownInitiallyOK() { Object o = new Object() { int k = 1; //@ initially k == 1;
    }; }

    void notVacuous() { Object o = new Object() { int k = 3; final int j = 4; //@ invariant k == 3;
        }; //@ assert false;
    }

    void nonNull() { Object o = new Object() { String s; }; }

    //@ signals (Exception) false;
    void exception(boolean b) { Object o = new Object() { { if (b) throw new RuntimeException(); } }; }

    enum E {
        A(1) { int z = 0; int w = 1/z; },
        BOK(2) { int z = 2; int w = 1/z; };
        //@ requires i > 0;
        E(int i) {}
    }

    static class InField { Object field = new Object() { int z = 0; int w = 1/z; }; }
    static class InStaticField { static Object field = new Object() { int z = 0; int w = 1/z; }; }
    static class InLambda { Supplier<Object> s = () -> new Object() { int z = 0; int w = 1/z; }; }
}
