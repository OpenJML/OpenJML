import java.util.Vector;

// As gitbug1462, for Vector. No feasibility checks: they time out for any program that adds to a Vector, without clone too;
// bad shows that the specs are not contradictory
@SuppressWarnings("unchecked")
public class TestJava {
    public static void vector() {
        Vector<String> a = new Vector<String>();
        a.add("a");
        Vector<String> c = (Vector<String>) a.clone();
        //@ assert c.size() == 1 && c.get(0) == a.get(0);
        c.add("b");
        //@ assert a.size() == 1;
    }

    public static void empty() {
        Vector<String> a = new Vector<String>();
        Vector<String> c = (Vector<String>) a.clone();
        //@ assert c.size() == 0;
    }

    public static void bad() {
        Vector<String> a = new Vector<String>();
        a.add("a");
        Vector<String> c = (Vector<String>) a.clone();
        //@ assert false; // ERROR
    }
}
