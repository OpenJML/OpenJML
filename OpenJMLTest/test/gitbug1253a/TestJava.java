// The specifications of a record may be in a .jml file (#1253): those of P, Q and N are in P.jml, Q.jml and N.jml.
// Lines marked ERROR are expected to be reported; no other check is.
public class TestJava {

    //@ requires a != 0;
    public static void constructor(int a) {
        P p = new P(a, "x");
        //@ check p.a() == a && p.s() == "x";
        //@ check false; // ERROR
    }

    public static void constructorPrecondition() {
        P p = new P(0, "x"); // ERROR
    }

    public static void invariant(P p) {
        //@ check p.a() != 0;
        //@ check p.s() != null; // ERROR
        //@ check false; // ERROR
    }

    // P.jml declares isEqualTo, which ignores s, and equals is implicit, so only equals compares s
    public static void equality(P p, P q) {
        //@ check p.isEqualTo(q) == (p.a() == q.a());
        boolean b = p.equals(q);
        //@ check b ==> p.isEqualTo(q);
        //@ check p.isEqualTo(q) ==> b; // ERROR
        //@ check false; // ERROR
    }

    public static void method(Q q) {
        //@ check q.lo() <= q.hi();
        int n = q.length();
        //@ check n == q.hi() - q.lo() && n >= 0;
        //@ check false; // ERROR
    }

    // Q.jml says nothing about equality, so equals and isEqualTo are generated
    public static void generated(Q q, Q r) {
        boolean b = q.equals(r);
        //@ check b == (q.lo() == r.lo() && q.hi() == r.hi());
        //@ check b == q.isEqualTo(r);
        //@ check false; // ERROR
    }

    // Q.jml specifies the compact constructor
    public static void compact() {
        Q q = new Q(1, 3);
        //@ check q.lo() == 1 && q.hi() == 3;
        Q r = new Q(3, 1); // ERROR
    }

    // The nullness in N.jml holds for the implicit constructor and accessor
    public static void nullness(N n) {
        N m = new N(1, null);
        //@ check m.s() == null;
        //@ check n.s() != null; // ERROR
        //@ check false; // ERROR
    }
}
