import java.util.*;

// addFirst and addLast of a set need not add an element, and always throw an exception for a sorted set (#1530)
public class Test {

    public static void sortedFirst(TreeSet<String> s, String a) {
        try {
            s.addFirst(a);
        } catch (UnsupportedOperationException e) {
            //@ check false; // ERROR
        }
    }

    public static void sortedLast(TreeSet<String> s, String a) {
        try {
            s.addLast(a);
        } catch (UnsupportedOperationException e) {
            //@ check false; // ERROR
        }
    }

    public static void linkedFirst(LinkedHashSet<String> s, String a) {
        s.clear();
        s.addFirst(a);
        s.addFirst(a);
        //@ check s.size() == 2; // ERROR
    }

    public static void linkedLast(LinkedHashSet<String> s, String a) {
        s.clear();
        s.addLast(a);
        s.addLast(a);
        //@ check s.size() == 2; // ERROR
    }

    public static void list(List<String> s, String a) {
        s.clear();
        s.addLast(a);
        s.addLast(a);
        s.addFirst(a);
        //@ check s.size() == 3;
    }

    public static void deque(Deque<String> s, String a) {
        s.clear();
        s.addLast(a);
        s.addLast(a);
        s.addFirst(a);
        //@ check s.size() == 3;
    }
}
