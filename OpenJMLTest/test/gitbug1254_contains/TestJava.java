// After a is added to an empty collection, the collection does not contain b if b is not equal to a (#1254).
// No hint is to be added here: gitbug1254_collections has the same proof with a hint.
import java.util.*;

public class TestJava {
    public static void list(Integer a, Integer b) {
        ArrayList<Integer> q = new ArrayList<Integer>();
        //@ assume !a.equals(b);
        q.add(a);
        boolean y = q.contains(b);
        //@ check !y;
    }

    public static void queue(Integer a, Integer b) {
        PriorityQueue<Integer> q = new PriorityQueue<Integer>();
        //@ assume !a.equals(b);
        q.add(a);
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
