import java.util.*;

// A change of one collection leaves the others unchanged (#1533)
public class Test {

    //@ requires c != s;
    public static void clearSet(HashSet<String> s, HashSet<String> c) {
        s.clear();
        //@ check c.values == \old(c.values);
        //@ check c.isEmpty(); // ERROR
    }

    //@ requires c != s;
    public static void addToSet(HashSet<String> s, HashSet<String> c, String a) {
        s.add(a);
        //@ check c.values == \old(c.values);
        //@ check c.isEmpty(); // ERROR
    }

    //@ requires c != s;
    public static void clearDeque(ArrayDeque<String> s, ArrayDeque<String> c) {
        s.clear();
        //@ check c.values == \old(c.values);
        //@ check c.isEmpty(); // ERROR
    }

    //@ requires c != s;
    public static void clearList(ArrayList<String> s, ArrayList<String> c) {
        s.clear();
        //@ check c.values == \old(c.values);
        //@ check c.isEmpty(); // ERROR
    }

    // Both may be views of the same collection or array
    //@ requires c != s;
    public static void clearCollection(Collection<String> s, Collection<String> c) {
        s.clear();
        //@ check c.values == \old(c.values); // ERROR
    }
}
