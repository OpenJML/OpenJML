// The examples of #1386: a write to an element of a \seq, whose equalityState is mapped into the container's
// equalityState, may change the container's model methods, isEqualTo and uniqueHash() among them
public class TestJava {
    public static final class Elem {
        public int k; //@ in equalityState;
    }

    public static class C {
        //@ public model \seq<Elem> vals; in equalityState;
        //@ maps vals.equalityState \into equalityState;
        //@ public normal_behavior
        //@   reads equalityState;
        //@ public model pure boolean f();
    }

    public static class D {
        //@ public model \seq<Elem> vals; in equalityState;
        //@ maps vals.equalityState \into equalityState;
        //@ also public normal_behavior
        //@   reads this.equalityState, obj.equalityState;
        //@ public model pure boolean isEqualTo(nullable Object obj);
    }

    //@ public normal_behavior
    //@   assignable o.equalityState;
    public static void touch(Elem o) { }

    public static void ownMethod(C a, Elem e) {
        //@ assume a.vals.length > 0 && a.vals[0] == e;
        //@ ghost boolean r = a.f();
        touch(e);
        //@ check r == a.f(); // ERROR
    }

    public static void equality(D a, D b, Elem e) {
        //@ assume a.vals.length > 0 && a.vals[0] == e;
        //@ ghost boolean r = a.isEqualTo(b);
        touch(e);
        //@ check r == a.isEqualTo(b); // ERROR
    }

    public static void hash(D a, Elem e) {
        //@ assume a.vals.length > 0 && a.vals[0] == e;
        //@ ghost \bigint u = a.uniqueHash();
        touch(e);
        //@ check u == a.uniqueHash(); // ERROR
    }
}
