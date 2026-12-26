// Map lookups by an equal but distinct key (#1094): equals is tied to uniqueHash through isEqualTo (#1255)
import java.util.*;

public class M {

    public static final class P {
        public final int x; //@ in equalityState;
        //@ public normal_behavior
        //@   ensures this.x == x;
        //@ pure
        public P(int x) { this.x = x; }

        //@ also public normal_behavior
        //@   reads this.equalityState, obj.equalityState;
        //@   ensures \result <==> (obj instanceof P && ((P)obj).x == x);
        //@ public model pure boolean isEqualTo(nullable Object obj);

        //@ also public normal_behavior
        //@   reads this.equalityState;
        //@   ensures \result == x;
        //@ public model pure int theHashCode();

        //@ also public normal_behavior
        //@   ensures \result == isEqualTo(obj);
        //@ spec_pure
        @Override
        public boolean equals(/*@ nullable */ Object obj) { return obj instanceof P p && p.x == x; }

        //@ also public normal_behavior
        //@   ensures \result == theHashCode();
        //@ spec_pure
        @Override
        public int hashCode() { return x; }
    }

    // Non-final: a generic receiver is not known distinct from it (#1401)
    public static class P2 {
        public final int x; //@ in equalityState;
        //@ public normal_behavior
        //@   ensures this.x == x;
        //@ pure
        public P2(int x) { this.x = x; }

        //@ also public normal_behavior
        //@   reads this.equalityState, obj.equalityState;
        //@   ensures \result <==> (obj instanceof P2 && ((P2)obj).x == x);
        //@ public model pure boolean isEqualTo(nullable Object obj);

        //@ also public normal_behavior
        //@   reads this.equalityState;
        //@   ensures \result == x;
        //@ public model pure int theHashCode();

        //@ also public normal_behavior
        //@   ensures \result == isEqualTo(obj);
        //@ spec_pure
        @Override
        public boolean equals(/*@ nullable */ Object obj) { return obj instanceof P2 p && p.x == x; }

        //@ also public normal_behavior
        //@   ensures \result == theHashCode();
        //@ spec_pure
        @Override
        public int hashCode() { return x; }
    }

    // User class whose equals is not linked to isEqualTo
    public static final class Q {
        public final int x;
        //@ public normal_behavior
        //@   ensures this.x == x;
        //@ pure
        public Q(int x) { this.x = x; }

        //@ also public normal_behavior
        //@   ensures \result <==> (obj instanceof Q && ((Q)obj).x == x);
        //@ spec_pure
        @Override
        public boolean equals(/*@ nullable */ Object obj) { return obj instanceof Q q && q.x == x; }
    }

    //@ requires a.equals(b) && a != b;
    public void stringKey(HashMap<String,Integer> map, String a, String b, Integer v) {
        map.put(a, v);
        //@ assert map.get(b) == v;
        //@ assert map.containsKey(b);
    }

    //@ requires a.equals(b) && a != b;
    public void integerKey(HashMap<Integer,String> map, Integer a, Integer b, String v) {
        map.put(a, v);
        //@ assert map.get(b) == v;
    }

    //@ requires !a.equals(b);
    public void distinctKeys(HashMap<String,Integer> map, String a, String b, Integer v, Integer w) {
        map.put(a, v);
        map.put(b, w);
        //@ assert map.get(a) == v;
    }

    public void stringValue(HashMap<Integer,String> map, Integer k) {
        String s = new String("abc");
        map.put(k, s);
        //@ assert s.equals("abc");
        //@ assert map.containsValue("abc");
    }

    public void stringValueNoEquals(HashMap<Integer,String> map, Integer k) {
        String s = new String("abc");
        map.put(k, s);
        //@ assert map.containsValue("abc"); // ERROR: equal contents do not give equal uniqueHash without an equals term (#1094)
    }

    //@ requires a.equals(b) && a != b;
    public void userKey(HashMap<P,Integer> map, P a, P b, Integer v) {
        map.put(a, v);
        //@ assert map.get(b) == v;
    }

    //@ requires a.equals(b) && a != b;
    public void nonFinalUserKey(HashMap<P2,Integer> map, P2 a, P2 b, Integer v) {
        map.put(a, v);
        //@ assert map.get(b) == v; // ERROR: map might alias a or b (#1401)
    }

    //@ requires a.equals(b) && a != b;
    public void unlinkedUserKey(HashMap<Q,Integer> map, Q a, Q b, Integer v) {
        map.put(a, v);
        //@ assert map.get(b) == v; // ERROR: Q.equals is not linked to uniqueHash
    }
}
