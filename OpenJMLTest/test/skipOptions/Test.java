import org.jmlspecs.annotation.*;

// skipesc and skiprac as options, scoped as other options are: an inner scope can turn them off again.
// The checks labeled BAD, and only those, are to be reported.
public class Test {

    @Options({"--skipesc","--skiprac"})
    static void m1() { //@ check false;
    }

    //@ @Options({"--skipesc","--skiprac"})
    static void m2() { //@ check false;
    }

    @SkipEsc @SkipRac @Options("--check-feasibility=none")
    static void m3() { //@ check false;
    }

    static void bad() { //@ check false; // BAD
    }

    @Options({"--skipesc","--skiprac"})
    static class N {
        static void m() { //@ check false;
        }
        @Options({"--no-skipesc","--no-skiprac"})
        static void bad() { //@ check false; // BAD
        }
        static void m2() { //@ check false;
        }
        static class NN {
            static void m() { //@ check false;
            }
        }
        @Options({"--skipesc=false","--skiprac=false"})
        static class On {
            static void bad() { //@ check false; // BAD
            }
            /*@ skipesc skiprac */ static void m() { //@ check false;
            }
        }
    }

    /*@ skipesc skiprac */ static class P {
        static void m() { //@ check false;
        }
        @Options({"--no-skipesc","--no-skiprac"})
        static void bad() { //@ check false; // BAD
        }
    }

    // The options are those of the enclosing scope again
    static void bad2() { //@ check false; // BAD
    }

    public static void main(String... args) {
        m1();
        m2();
        m3();
        bad();
        N.m();
        N.bad();
        N.m2();
        N.NN.m();
        N.On.bad();
        N.On.m();
        P.m();
        P.bad();
        bad2();
        new Top().m();
    }
}

@Options({"--skipesc","--skiprac"})
class Top {
    void m() { //@ check false;
    }
}
