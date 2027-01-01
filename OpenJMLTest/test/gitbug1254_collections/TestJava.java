import java.util.*;

// A change to a collection leaves the equality of unrelated objects unchanged: its values are an instance model field, though
// declared in an interface, and it has no viewed array (#1254)
public class TestJava {

    //@ assignable q.values;
    public static void frame(ArrayList<Integer> q, Integer a, Object o) {
        //@ ghost Object oa = a;
        //@ ghost \bigint h = oa.uniqueHash();
        //@ ghost \bigint g = q.uniqueHash();
        q.add(a);
        //@ check h == oa.uniqueHash();
        //@ check h == a.uniqueHash();
        //@ check g == q.uniqueHash(); // ERROR
    }

    //@ assignable q.values;
    public static void unrelated(ArrayList<Integer> q, Integer a, Object o) {
        //@ ghost \bigint h = o.uniqueHash();
        q.add(a);
        //@ check h == o.uniqueHash(); // ERROR: o may be q
    }

    //@ assignable q.values;
    public static void equality(ArrayList<Integer> q, Integer a, Integer b) {
        //@ assume !a.equals(b);
        q.add(a);
        //@ check !b.isEqualTo(a); // workaround; without it: gitbug1254_contains
        boolean y = q.contains(b);
    }

    public static void containsInteger(Integer a, Integer b) {
        ArrayList<Integer> q = new ArrayList<Integer>();
        //@ assume !a.equals(b);
        q.add(a);
        //@ check !b.isEqualTo(a); // workaround; without it: gitbug1254_contains
        boolean y = q.contains(b);
        //@ check !y;
    }

    // Different contents have different values of uniqueHash()
    public static void containsString(String a, String b) {
        ArrayList<String> q = new ArrayList<String>();
        //@ assume !a.equals(b);
        q.add(a);
        boolean y = q.contains(b);
        //@ check !y;
    }

    // A list that is a view of an array
    public static void view(Integer[] a) {
        //@ assume a.length == 2;
        List<Integer> v = Arrays.asList(a);
        //@ ghost \bigint h = v.uniqueHash();
        v.set(0, 7);
        //@ check h == v.uniqueHash(); // ERROR
    }

    public static void viewThroughArray(Integer[] a) {
        //@ assume a.length == 2;
        List<Integer> v = Arrays.asList(a);
        //@ ghost \bigint h = v.uniqueHash();
        a[0] = 7;
        //@ check h == v.uniqueHash(); // ERROR
    }
}
