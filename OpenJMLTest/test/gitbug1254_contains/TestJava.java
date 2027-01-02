// After a is added to an empty collection, the collection does not contain b if b is not equal to a (#1254).
// ESC does not prove this for Integer elements. The methods marked ORIGINAL are the reported problem: do not change them.
// The methods named ...Annotated are the same with the annotation that makes the proof succeed.
import java.util.*;

public class TestJava {
    // ORIGINAL
    public static void list(Integer a, Integer b) {
        ArrayList<Integer> q = new ArrayList<Integer>();
        //@ assume !a.equals(b);
        q.add(a);
        boolean y = q.contains(b);
        //@ check !y; // not proved
    }

    public static void listAnnotated(Integer a, Integer b) {
        ArrayList<Integer> q = new ArrayList<Integer>();
        //@ assume !a.equals(b);
        q.add(a);
        //@ check !b.isEqualTo(a);
        boolean y = q.contains(b);
        //@ check !y;
    }

    // ORIGINAL
    public static void queue(Integer a, Integer b) {
        PriorityQueue<Integer> q = new PriorityQueue<Integer>();
        //@ assume !a.equals(b);
        q.add(a);
        boolean y = q.contains(b);
        //@ check !y; // not proved
    }

    public static void queueAnnotated(Integer a, Integer b) {
        PriorityQueue<Integer> q = new PriorityQueue<Integer>();
        //@ assume !a.equals(b);
        q.add(a);
        //@ check !b.isEqualTo(a);
        boolean y = q.contains(b);
        //@ check !y;
    }

    public static void listString(String a, String b) {
        ArrayList<String> q = new ArrayList<String>();
        //@ assume !a.equals(b);
        q.add(a);
        boolean y = q.contains(b);
        //@ check !y;
    }

    public static void mayBeEqual(Integer a, Integer b) {
        ArrayList<Integer> q = new ArrayList<Integer>();
        q.add(a);
        boolean y = q.contains(b);
        //@ check !y; // ERROR: a and b may be equal
    }
}
