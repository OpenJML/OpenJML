// The reads clause of a callee names a group of a formal: the argument's own type, where it is more specific than
// the formal's, says what is in the group (#1254)
public class TestJava {
    static final class Elem {
        public int k; //@ in equalityState;
    }

    static class Base {
        //@ public normal_behavior
        //@   reads this.equalityState, o.equalityState;
        //@ public model pure boolean g(Object o);

        //@ public normal_behavior
        //@   reads o.equalityState;
        //@ public model pure static int s(Object o);

        //@ public normal_behavior
        //@   reads o.equalityState;
        //@ public model pure static <T> int gen(T o);
    }

    // final: no subclass can put other arrays in equalityState
    static final class D extends Base {
        public Elem e = new Elem(); //@ in equalityState; maps e.equalityState \into equalityState;
        public int[] a = new int[3]; //@ in equalityState; maps a[*] \into equalityState;
    }

    public static void argument(D a, D b) {
        //@ assume a.e != b.e;
        //@ ghost boolean r = a.g(b);
        b.e.k = 5;
        //@ check r == a.g(b); // ERROR
    }

    public static void receiver(D a, D b) {
        //@ assume a.e != b.e;
        //@ ghost boolean r = a.g(b);
        a.e.k = 5;
        //@ check r == a.g(b); // ERROR
    }

    public static void neither(D a, D b, Elem e) {
        //@ assume a.e != e && b.e != e;
        //@ ghost boolean r = a.g(b);
        e.k = 5;
        //@ check r == a.g(b);
    }

    public static void staticMethod(D b) {
        //@ ghost int r = Base.s(b);
        b.e.k = 5;
        //@ check r == Base.s(b); // ERROR
    }

    public static void array(D b) {
        //@ assume b.a.length == 3;
        //@ ghost int r = Base.s(b);
        b.a[0] = 5;
        //@ check r == Base.s(b); // ERROR
    }

    public static void otherArray(D b, int[] x) {
        //@ assume x != b.a && x.length == 3;
        //@ ghost int r = Base.s(b);
        x[0] = 5;
        //@ check r == Base.s(b);
    }

    public static void typeVariable(D b) {
        //@ ghost int r = Base.gen(b);
        b.e.k = 5;
        //@ check r == Base.gen(b); // ERROR
    }
}
