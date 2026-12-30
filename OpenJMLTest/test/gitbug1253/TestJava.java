import java.util.List;

// The implicit equals of a record is specified by comparing the components; isEqualTo is also defined if all
// components are immutable (#1253). Lines marked ERROR are expected to be reported; no other check is.
public class TestJava {
    enum Color { RED, GREEN }
    record P(int x, boolean b) {}
    record D(double d, float f) {}
    record S(String s, /*@ nullable */ Integer n) {}
    record E(Color c, int[] a) {}
    record N(P p, String s) {}
    record G<T>(T t, int n) {}
    record Names(int o, int obj) {}
    record Empty() {}

    // isEqualTo and equals are defined, over a mutable field
    static class Def {
        public int k; //@ in equalityState;
        //@ public normal_behavior
        //@   ensures this.k == k;
        //@ pure
        public Def(int k) { this.k = k; }
        //@ also public normal_behavior
        //@   reads this.equalityState, obj.equalityState;
        //@   ensures \result == (obj instanceof Def && k == ((Def)obj).k);
        //@ public model pure boolean isEqualTo(nullable Object obj);
        //@ also public normal_behavior
        //@   assignable privateState;
        //@   ensures \result == isEqualTo(o);
        public boolean equals(/*@ nullable */ Object o) { return o instanceof Def d && d.k == k; }
        //@ skipesc
        public int hashCode() { return k; }
    }
    record RDef(Def d) {}

    // equals is overridden, but isEqualTo is not defined
    static class Undef {
        public int k; //@ in objectState;
        //@ also public normal_behavior
        //@   assignable privateState;
        //@   ensures \result == (o instanceof Undef && ((Undef)o).k == k);
        public boolean equals(/*@ nullable */ Object o) { return o instanceof Undef u && u.k == k; }
        //@ skipesc
        public int hashCode() { return k; }
    }
    record RUndef(Undef u, int n) {}

    // isEqualTo is defined, but equals is not: they differ
    static class NoEquals {
        public final int k;
        //@ public normal_behavior
        //@   ensures this.k == k;
        //@ pure
        public NoEquals(int k) { this.k = k; }
        //@ also public normal_behavior
        //@   reads this.equalityState, obj.equalityState;
        //@   ensures \result == (obj instanceof NoEquals && k == ((NoEquals)obj).k);
        //@ public model pure boolean isEqualTo(nullable Object obj);
    }
    record RNoEquals(NoEquals q) {}

    // A record with its own equals
    record Own(int x) {
        public boolean equals(/*@ nullable */ Object o) { return this == o; }
    }
    record ROwn(Own w) {}

    // A record with its own isEqualTo, unrelated to the implicit equals
    record OwnModel(int x) {
        //@ also public normal_behavior
        //@   ensures obj instanceof OwnModel ==> \result;
        //@ public model pure boolean isEqualTo(nullable Object obj);
    }

    record Node(int v, /*@ nullable */ Node next) {}

    static void primitives() {
        P a = new P(1, true);
        boolean b = a.equals(new P(1, true));
        //@ check b;
        b = a.equals(new P(2, true));
        //@ check !b;
        b = a.equals(new P(1, false));
        //@ check !b;
        b = a.equals("x");
        //@ check !b;
        b = a.equals(null);
        //@ check !b;
        //@ check false; // ERROR
    }

    static void primitivesModel(P a, P c) {
        P p = new P(1, true), q = new P(1, true);
        //@ check p.isEqualTo(q);
        //@ check a.isEqualTo(c) == (a.x == c.x && a.b == c.b);
        //@ check !a.isEqualTo(null) && a.isEqualTo(a);
        boolean b = a.equals(c);
        //@ check b == a.isEqualTo(c);
        //@ check b; // ERROR
        //@ check false; // ERROR
    }

    // NaN equals NaN, and 0.0 does not equal -0.0
    static void floating(double d, float f) {
        boolean b = new D(d, f).equals(new D(d, f));
        //@ check b;
        b = new D(Double.NaN, Float.NaN).equals(new D(Double.NaN, Float.NaN));
        //@ check b;
        b = new D(0.0, 0.0f).equals(new D(-0.0, 0.0f));
        //@ check !b;
        b = new D(0.0, 0.0f).equals(new D(0.0, -0.0f));
        //@ check !b;
        //@ check false; // ERROR
    }

    // The implicit constructor and accessor keep NaN and the sign of zero
    static void floatingValue(double d) {
        D a = new D(Double.NaN, Float.NaN);
        double x = a.d();
        //@ check Double.isNaN(x) && Float.isNaN(a.f);
        a = new D(d, -0.0f);
        x = a.d();
        //@ check Double.identical(x, d) && !Float.identical(a.f, 0.0f);
        //@ check false; // ERROR
    }

    static void references(String s) {
        boolean b = new S(s, 2).equals(new S(s, 2));
        //@ check b;
        b = new S(s, 2).equals(new S(s, 3));
        //@ check !b;
        b = new S(s, null).equals(new S(s, 3));
        //@ check !b;
        b = new S(s, null).equals(new S(s, null));
        //@ check b;
        //@ check false; // ERROR
    }

    // Arrays and enum constants are compared by identity
    static void identity(int[] x) {
        boolean b = new E(Color.RED, x).equals(new E(Color.RED, x));
        //@ check b;
        b = new E(Color.RED, x).equals(new E(Color.GREEN, x));
        //@ check !b;
        b = new E(Color.RED, new int[1]).equals(new E(Color.RED, new int[1]));
        //@ check !b;
        //@ check false; // ERROR
    }

    static void nested(String s) {
        boolean b = new N(new P(1, true), s).equals(new N(new P(1, true), s));
        //@ check b;
        b = new N(new P(1, true), s).equals(new N(new P(2, true), s));
        //@ check !b;
        N m = new N(new P(1, true), s), n = new N(new P(1, true), s);
        //@ check m.isEqualTo(n);
        //@ check false; // ERROR
    }

    // Component names that coincide with formal parameter names
    static void names(Names a, Names c) {
        boolean b = a.equals(c);
        //@ check b == (a.o == c.o && a.obj == c.obj);
        //@ check a.isEqualTo(c) == b;
        //@ check false; // ERROR
    }

    static void empty(Empty a, Empty c) {
        boolean b = a.equals(c);
        //@ check b && a.isEqualTo(c);
        //@ check false; // ERROR
    }

    //@ requires r.d != s.d && r.d.k == s.d.k && 0 <= r.d.k < 100;
    static void mutableReceiver(RDef r, RDef s) {
        boolean b = r.equals(s);
        //@ check b;
        r.d.k = r.d.k + 1;
        b = r.equals(s);
        //@ check !b;
        //@ check false; // ERROR
    }

    //@ requires r.d != s.d && r.d.k == s.d.k && 0 <= r.d.k < 100;
    static void mutableArgument(RDef r, RDef s) {
        boolean b = r.equals(s);
        //@ check b;
        s.d.k = s.d.k + 1;
        b = r.equals(s);
        //@ check !b;
        //@ check false; // ERROR
    }

    // No isEqualTo is defined for a record with a mutable component
    static void mutableModel(RDef r, RDef s) {
        //@ check r.d.k == s.d.k ==> r.isEqualTo(s); // ERROR
    }

    //@ requires r.u != s.u && 0 <= r.u.k < 100;
    static void undefined(RUndef r, RUndef s) {
        boolean b = r.equals(s);
        r.u.k = r.u.k + 1;
        boolean c = r.equals(s);
        //@ check b == c; // ERROR
        //@ check c ==> r.n == s.n;
    }

    static void undefinedSame(Undef u) {
        boolean b = new RUndef(u, 1).equals(new RUndef(u, 1));
        //@ check b;
        b = new RUndef(u, 1).equals(new RUndef(u, 2));
        //@ check !b;
        //@ check false; // ERROR
    }

    static <T> void generic(T t, T u) {
        boolean b = new G<T>(t, 1).equals(new G<T>(t, 1));
        //@ check b;
        b = new G<T>(t, 1).equals(new G<T>(u, 2));
        //@ check !b;
        b = new G<T>(t, 1).equals(new G<T>(u, 1));
        //@ check b; // ERROR
        //@ check !b; // ERROR
    }

    static void noEquals() {
        boolean b = new RNoEquals(new NoEquals(1)).equals(new RNoEquals(new NoEquals(1)));
        //@ check b; // ERROR: false at run time
    }

    static void ownEquals(Own a, Own c) {
        //@ assume a.x == c.x;
        boolean b = new ROwn(a).equals(new ROwn(c));
        //@ check b; // ERROR: false at run time
    }

    static void ownModel() {
        OwnModel m = new OwnModel(1), n = new OwnModel(2);
        boolean b = m.equals(n);
        //@ check !b;
        //@ check m.isEqualTo(n);
        //@ check false; // ERROR
    }

    static void recursive(Node n) {
        boolean b = new Node(1, n).equals(new Node(1, n));
        //@ check b;
        b = new Node(1, null).equals(new Node(2, null));
        //@ check !b;
        //@ check false; // ERROR
    }

    // The call of equals assigns only a.privateState
    static int count;
    //@ assignable a.privateState;
    static void frame(P a, P c) {
        int old = count;
        boolean b = a.equals(c);
        //@ check count == old && a.x == \old(a.x);
    }
}
