// A container's isEqualTo and uniqueHash() follow writes to its elements, by assignment or by a call, and are kept
// by writes to other objects (#1254, #1386)
import java.util.*;

public class TestJava {
    public static final class Elem {
        public int k; //@ in equalityState;
        public int other;

        //@ also public normal_behavior
        //@   reads this.equalityState, obj.equalityState;
        //@   ensures \result <==> (obj instanceof Elem && k == ((Elem)obj).k);
        //@ public model pure boolean isEqualTo(nullable Object obj);
    }

    public static class Box {
        public Elem e = new Elem(); //@ in equalityState; maps e.equalityState \into equalityState;
    }

    //@ public normal_behavior
    //@   assignable o.equalityState;
    public static void touch(Elem o) { }

    //@ requires a.values.length > 0 && a.values[0] == e;
    public static void listAssign(List<Elem> a, List<Elem> b, Elem e) {
        //@ ghost boolean r = a.isEqualTo(b);
        e.k = 5;
        //@ check r == a.isEqualTo(b); // ERROR
    }

    //@ requires a.values.length > 0 && a.values[0] == e;
    public static void listCall(List<Elem> a, List<Elem> b, Elem e) {
        //@ ghost boolean r = a.isEqualTo(b);
        touch(e);
        //@ check r == a.isEqualTo(b); // ERROR
    }

    //@ requires a.values.length > 0 && a.values[0] == e;
    public static void hashAssign(List<Elem> a, Elem e) {
        //@ ghost \bigint u = a.uniqueHash();
        e.k = 5;
        //@ check u == a.uniqueHash(); // ERROR
    }

    public static void hashField(Box a) {
        //@ ghost \bigint u = a.uniqueHash();
        a.e.k = 5;
        //@ check u == a.uniqueHash(); // ERROR
    }

    // Before #1254 this state was contradictory
    //@ requires a != b && e != g && a.values.length == 1 && b.values.length == 1;
    //@ requires a.values[0] == e && b.values[0] == g && e.k == g.k && a.isEqualTo(b);
    public static void feasible(List<Elem> a, List<Elem> b, Elem e, Elem g) {
        e.k = g.k == 0 ? 1 : 0;
        //@ ghost boolean r = a.isEqualTo(b);
        //@ check false; // ERROR
    }

    // Writes that cannot change a container's value

    //@ requires a.values.length > 0 && a.values[0] == e;
    public static void otherField(List<Elem> a, List<Elem> b, Elem e) {
        //@ ghost boolean r = a.isEqualTo(b);
        //@ ghost \bigint u = a.uniqueHash();
        e.other = 5;
        //@ check r == a.isEqualTo(b);
        //@ check u == a.uniqueHash();
    }

    //@ requires (\forall \bigint i; 0 <= i < a.values.length; a.values[i] != e);
    //@ requires (\forall \bigint i; 0 <= i < b.values.length; b.values[i] != e);
    public static void otherAssign(List<Elem> a, List<Elem> b, Elem e) {
        //@ ghost boolean r = a.isEqualTo(b);
        //@ ghost \bigint u = a.uniqueHash();
        e.k = 5;
        //@ check r == a.isEqualTo(b);
        //@ check u == a.uniqueHash();
    }

    //@ requires (\forall \bigint i; 0 <= i < a.values.length; a.values[i] != e);
    //@ requires (\forall \bigint i; 0 <= i < b.values.length; b.values[i] != e);
    public static void otherCall(List<Elem> a, List<Elem> b, Elem e) {
        //@ ghost boolean r = a.isEqualTo(b);
        //@ ghost \bigint u = a.uniqueHash();
        touch(e);
        //@ check r == a.isEqualTo(b);
        //@ check u == a.uniqueHash();
    }

    // A map indexed by uniqueHash(): a key that changes may be lost, one that does not is found

    public static void keyChanged(Map<Box,String> m, Box a, String v) {
        m.put(a, v);
        a.e.k = 5;
        //@ check m.containsKey(a); // ERROR
    }

    public static void keyKept(Map<Box,String> m, Box a, Elem e, String v) {
        //@ assume a.e != e;
        m.put(a, v);
        e.k = 5;
        //@ check m.containsKey(a);
        //@ check m.get(a) == v;
    }

    // Equal strings have equal hashes in every state, not only the initial one
    public static void strings(Elem e, String s, String t) {
        //@ assume s.chars == t.chars;
        e.k = 5;
        //@ check s.uniqueHash() == t.uniqueHash();
        e.k = 6;
        //@ check s.uniqueHash() == t.uniqueHash();
        //@ check false; // ERROR
    }
}
