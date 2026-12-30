import java.util.ArrayList;
import java.util.LinkedList;

// The result of clone satisfies the invariants of its class, and is not linked to the original
@SuppressWarnings("unchecked")
public class TestJava {
    public static void array() {
        ArrayList<String> a = new ArrayList<String>();
        a.add("a");
        ArrayList<String> c = (ArrayList<String>) a.clone();
        //@ assert c.size() == 1 && c.get(0) == a.get(0);
        c.add("b");
        //@ assert a.size() == 1;
    }

    public static void linked() {
        LinkedList<String> a = new LinkedList<String>();
        a.add("a");
        LinkedList<String> c = (LinkedList<String>) a.clone();
        //@ assert c.size() == 1 && c.get(0) == a.get(0);
        c.add("b");
        //@ assert a.size() == 1;
    }

    public static void empty() {
        ArrayList<String> a = new ArrayList<String>();
        ArrayList<String> c = (ArrayList<String>) a.clone();
        LinkedList<String> b = new LinkedList<String>();
        LinkedList<String> d = (LinkedList<String>) b.clone();
        //@ assert c.size() == 0 && d.size() == 0;
    }

    public static void bad() {
        ArrayList<String> a = new ArrayList<String>();
        a.add("a");
        ArrayList<String> c = (ArrayList<String>) a.clone();
        c.add("b");
        //@ assert c.size() == 1; // ERROR
    }
}
