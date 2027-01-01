import java.util.*;

// remove(Object) compares with equals, not == (#1520)
public class Test {

    //@ requires c.values.length == 1 && c.values[0] != null && c.values[0] != o;
    //@ requires !c.containsNull && c.contains(o);
    public static void collection(Collection<String> c, String o) {
        boolean b = c.remove(o);
        //@ check b;
        //@ check c.values.length == 0;
        //@ check false; // ERROR
    }

    //@ requires c.values.length == 1 && c.values[0] != null;
    //@ requires !c.containsNull && !c.contains(o);
    public static void collectionAbsent(Collection<String> c, String o) {
        boolean b = c.remove(o);
        //@ check !b;
        //@ check c.values.length == 1;
        //@ check false; // ERROR
    }

    //@ requires c.values.length == 1 && c.values[0] != null && c.values[0] != o;
    //@ requires !c.containsNull && c.contains(o);
    public static void list(List<String> c, String o) {
        boolean b = c.remove(o);
        //@ check b;
        //@ check c.values.length == 0;
        //@ check false; // ERROR
    }

    //@ requires c.values.length == 1 && c.values[0] != null;
    //@ requires !c.containsNull && !c.contains(o);
    public static void listAbsent(List<String> c, String o) {
        boolean b = c.remove(o);
        //@ check !b;
        //@ check c.values.length == 1;
        //@ check false; // ERROR
    }

    //@ requires c.values.length == 1 && c.values[0] != null && c.values[0] != o;
    //@ requires !c.containsNull && c.contains(o);
    public static void arrayList(ArrayList<String> c, String o) {
        boolean b = c.remove(o);
        //@ check b;
        //@ check c.values.length == 0;
        //@ check false; // ERROR
    }

    //@ requires c.values.length == 1 && c.values[0] != null;
    //@ requires !c.containsNull && !c.contains(o);
    public static void arrayListAbsent(ArrayList<String> c, String o) {
        boolean b = c.remove(o);
        //@ check !b;
        //@ check c.values.length == 1;
        //@ check false; // ERROR
    }

    //@ requires c.values.length == 1 && c.values[0] != null && c.values[0] != o;
    //@ requires !c.containsNull && c.contains(o);
    public static void linkedList(LinkedList<String> c, String o) {
        boolean b = c.remove(o);
        //@ check b;
        //@ check c.values.length == 0;
        //@ check false; // ERROR
    }

    //@ requires c.values.length == 1 && c.values[0] != null;
    //@ requires !c.containsNull && !c.contains(o);
    public static void linkedListAbsent(LinkedList<String> c, String o) {
        boolean b = c.remove(o);
        //@ check !b;
        //@ check c.values.length == 1;
        //@ check false; // ERROR
    }

    //@ requires c.values.length == 1 && c.values[0] != null && c.values[0] != o;
    //@ requires !c.containsNull && c.contains(o);
    public static void deque(ArrayDeque<String> c, String o) {
        boolean b = c.remove(o);
        //@ check b;
        //@ check c.values.length == 0;
        //@ check false; // ERROR
    }

    //@ requires c.values.length == 1 && c.values[0] != null;
    //@ requires !c.containsNull && !c.contains(o);
    public static void dequeAbsent(ArrayDeque<String> c, String o) {
        boolean b = c.remove(o);
        //@ check !b;
        //@ check c.values.length == 1;
        //@ check false; // ERROR
    }

    //@ requires c.values.length == 1 && c.values[0] != null && c.values[0] != o;
    //@ requires !c.containsNull && c.contains(o);
    public static void set(HashSet<String> c, String o) {
        boolean b = c.remove(o);
        //@ check b;
        //@ check c.values.length == 0;
        //@ check false; // ERROR
    }

    //@ requires c.values.length == 1 && c.values[0] != null;
    //@ requires !c.containsNull && !c.contains(o);
    public static void setAbsent(HashSet<String> c, String o) {
        boolean b = c.remove(o);
        //@ check !b;
        //@ check c.values.length == 1;
        //@ check false; // ERROR
    }
}
