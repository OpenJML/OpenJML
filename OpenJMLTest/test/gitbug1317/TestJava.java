import java.util.*;

// TreeSet's mutators are not pure: after each call the set's size may differ (#1317)
public class TestJava {
    public static void add(TreeSet<String> t) {
        int n = t.size();
        t.add("a");
        //@ check t.size() == n;   // ERROR
    }

    public static void remove(TreeSet<String> t) {
        int n = t.size();
        t.remove("a");
        //@ check t.size() == n;   // ERROR
    }

    public static void clear(TreeSet<String> t) {
        int n = t.size();
        t.clear();
        //@ check t.size() == n;   // ERROR
    }

    //@ requires !c.containsNull;
    public static void addAll(TreeSet<String> t, List<String> c) {
        int n = t.size();
        t.addAll(c);
        //@ check t.size() == n;   // ERROR
    }

    public static void pollFirst(TreeSet<String> t) {
        int n = t.size();
        t.pollFirst();
        //@ check t.size() == n;   // ERROR
    }

    public static void pollLast(TreeSet<String> t) {
        int n = t.size();
        t.pollLast();
        //@ check t.size() == n;   // ERROR
    }
}
