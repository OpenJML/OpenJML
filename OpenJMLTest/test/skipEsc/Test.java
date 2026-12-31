import org.jmlspecs.annotation.*;

// skipesc on classes and methods. Every method here violates its specification: each 'bad' one must be reported
// and nothing else.
public class Test {

    //@ ensures \result == 1;
    int bad() { return 0; } // ERROR

    // Methods

    //@ ensures \result == 1;
    //@ skipesc
    int m1() { return 0; }

    //@ ensures \result == 1;
    @SkipEsc static int m2() { return 0; }

    //@ skipesc
    //@ model int m3() { check false; return 0; }

    /*@ skipesc */ Test() { //@ check false;
    }

    interface I {
        //@ ensures \result == 1;
        //@ skipesc
        default int d() { return 0; }
        //@ ensures \result == 1;
        @SkipEsc static int s() { return 0; }
        //@ ensures \result == 1;
        default int bad() { return 0; } // ERROR
    }

    // Classes, with everything in them

    /*@ skipesc */ static class N {
        /*@ non_null */ Object f = null;
        static int k = 0;
        //@ static invariant k == 1;
        //@ ensures \result == 1;
        int m() {
            class Local {
                //@ ensures \result == 1;
                int m() { return 0; }
            }
            return 0;
        }
        static class NN {
            //@ ensures \result == 1;
            int m() { return 0; }
        }
        Runnable r = new Runnable() {
            public void run() { //@ check false;
            }
        };
        static { //@ check false;
        }
    }

    @SkipEsc interface NI {
        //@ ensures \result == 1;
        default int d() { return 0; }
    }

    /*@ skipesc */ enum E {
        A { public void m() { //@ check false;
        } };
        public void m() { //@ check false;
        }
    }

    /*@ skipesc */ record R(int i) {
        //@ public invariant i > 0;
        //@ ensures \result == 1;
        int m() { return 0; }
    }

    //@ skipesc
    /*@ model static class M {
          void m() { check false; }
        } */

    void local() {
        /*@ skipesc */ class L {
            //@ ensures \result == 1;
            int m() { return 0; }
        }
        class Bad {
            //@ ensures \result == 1;
            int m() { return 0; } // ERROR
        }
    }

    // An inner scope can turn verification on again

    //@ skipesc
    void on() { //@ check false;
        @Options("--no-skipesc") class On {
            void bad() { //@ check false; // ERROR
            }
        }
        class Off {
            void m() { //@ check false;
            }
        }
    }

    // Not inherited; and the class's specifications still hold for its callers

    static class Sub extends N {
        //@ also ensures \result == 1;
        int m() { return 0; } // ERROR
    }

    static void caller() {
        int k = m2();
        //@ check k == 1;
        //@ check k == 2; // ERROR
    }
}

/*@ skipesc */ class Top1 {
    //@ ensures \result == 1;
    int m() { return 0; }
    static class Nested {
        //@ ensures \result == 1;
        int m() { return 0; }
    }
}

@SkipEsc class Top2 {
    //@ ensures \result == 1;
    int m() { return 0; }
}
