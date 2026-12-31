import org.jmlspecs.annotation.*;

// skiprac on classes and methods. Each method checks a false condition; only those labeled BAD may be reported.
public class Test {

    void bad() { //@ check false; // BAD
    }

    // Methods

    //@ skiprac
    void m1() { //@ check false;
    }

    @SkipRac static void m2() { //@ check false;
    }

    /*@ skiprac */ Test() { //@ check false;
    }

    interface I {
        //@ skiprac
        default void d() { //@ check false;
        }
        @SkipRac static void s() { //@ check false;
        }
        default void bad() { //@ check false; // BAD
        }
    }

    // JML that only RAC translates, and Java declarations with clauses, are no trouble in a skipped method
    //@ skiprac
    static void m4(int k) {
        //@ ghost \bigint b = (\sum int i; 0<=i<k; i);
        enum E { A; //@ public invariant true;
        }
        record P(int i) { //@ public invariant i == 0;
        }
        switch (k) {
            case 1: //@ check \old(k) == 5;
                break;
            default: //@ check b == 5;
        }
        //@ loop_invariant false;
        for (int i = 0; i < k; i++) { //@ check \old(k) == 7;
        }
        System.out.println(E.A + " " + new P(k));
    }

    // Classes, with everything in them

    /*@ skiprac */ static class N implements I {
        //@ ghost int g = 0; in mf;
        //@ model int mf;
        //@ represents mf = g;
        //@ invariant g == 0;
        void m() {
            //@ set g = 5;
            //@ ghost int h = g;
            //@ check h == 6;
            int c = 3;
            class Local {
                void m() { //@ check c == 4;
                }
            }
            new Local().m();
            Runnable r = () -> { //@ check c == 4;
            };
            r.run();
        }
        static class NN {
            void m() { //@ check false;
            }
        }
        Runnable r = new Runnable() {
            public void run() { //@ check false;
            }
        };
        static { //@ check false;
        }
        { //@ check false;
        }
    }

    @SkipRac interface NI {
        default void d() { //@ check false;
        }
    }

    /*@ skiprac */ enum E {
        A { public void m() { //@ check false;
        } };
        public void m() { //@ check false;
        }
    }

    /*@ skiprac */ record R(int i) {
        //@ public invariant i > 0;
        void m() { //@ check false;
        }
    }

    // The ghost and model members of a skipped class are still available to the checks elsewhere
    /*@ skiprac */ static class G {
        public int p = 1; //@ in mf;
        //@ ghost public \bigint g = (\sum int i; 0<=i<3; i);
        //@ model public int mf;
        //@ represents mf = (\max int i; 0<=i<3; i) + p;
        //@ pure
        //@ model public int q() { return (\max int i; 0<=i<3; i); }
        //@ ensures p == 2;
        void m() { }
    }

    /*@ skiprac */ class Inner {
        int v = k;
        void m() { k++; //@ check false;
        }
    }
    private int k = 7;

    void local() {
        int c = 3;
        /*@ skiprac */ class L {
            int m() { //@ check false;
                return c + k;
            }
        }
        System.out.println(new L().m());
        class Bad {
            void m() { //@ check c == 4; // BAD
            }
        }
        new Bad().m();
    }

    public static void main(String... args) {
        Test t = new Test();
        System.out.println("methods");
        t.m1();
        m2();
        m4(1);
        I i = new I() {};
        i.d();
        I.s();
        System.out.println("classes");
        N n = new N();
        n.m();
        n.r.run();
        new N.NN().m();
        new NI() {}.d();
        E.A.m();
        new R(1).m();
        t.new Inner().m();
        new Top1().m();
        new Top1.Nested().m();
        new Top2().m();
        System.out.println("not skipped");
        t.bad();
        i.bad();
        t.local();
        G g = new G();
        //@ check g.g == 3 && g.mf == 3 && g.q() == 2;
        //@ check g.g == 4; // BAD
        //@ check g.mf == 4; // BAD
        //@ check g.q() == 3; // BAD
        g.m(); // BAD: the caller checks the postcondition
    }
}

/*@ skiprac */ class Top1 {
    void m() { //@ check false;
    }
    static class Nested {
        void m() { //@ check false;
        }
    }
}

@SkipRac class Top2 {
    void m() { //@ check false;
    }
}
