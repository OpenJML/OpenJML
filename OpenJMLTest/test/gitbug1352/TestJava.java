// Removal through an iterator changes the underlying collection (#1352)
import java.util.*;

public class TestJava {

    //@ requires l.size() == 1;
    public static void iteratorRemove(List<Integer> l) {
        Iterator<Integer> it = l.iterator();
        if (it.hasNext()) {
            it.next();
            it.remove();
            //@ check l.size() == 1; // ERROR
        }
    }

    //@ requires s.size() == 1;
    public static void setIteratorRemove(Set<Integer> s) {
        Iterator<Integer> it = s.iterator();
        if (it.hasNext()) {
            it.next();
            it.remove();
            //@ check s.size() == 1; // ERROR
        }
    }

    //@ requires l.size() == 1;
    public static void listIteratorRemove(List<Integer> l) {
        ListIterator<Integer> it = l.listIterator(0);
        if (it.hasNext()) {
            it.next();
            it.remove();
            //@ check l.size() == 1; // ERROR
        }
    }

    //@ requires d.size() == 1;
    public static void descendingRemove(Deque<Integer> d) {
        Iterator<Integer> it = d.descendingIterator();
        if (it.hasNext()) {
            it.next();
            it.remove();
            //@ check d.size() == 1; // ERROR
        }
    }

    //@ requires l != other && l.viewed == null && l.viewedArray == null && other.viewed == null && other.size() == 1;
    //@ assignable l.values;
    public static void otherList(List<Integer> l, List<Integer> other) {
        Iterator<Integer> it = l.iterator();
        if (it.hasNext()) {
            it.next();
            it.remove();
            //@ check other.size() == 1; // OK: only l changes
        }
    }

    //@ requires l != other && other.size() == 1;
    //@ assignable l.values;
    public static void otherListView(List<Integer> l, List<Integer> other) {
        Iterator<Integer> it = l.iterator();
        if (it.hasNext()) {
            it.next();
            it.remove();
            //@ check other.size() == 1; // ERROR: l may be a view of other
        }
    }

    //@ assignable \nothing;
    public static void frame(List<Integer> l) {
        Iterator<Integer> it = l.iterator();
        if (it.hasNext()) {
            it.next();
            it.remove(); // ERROR: changes l
        }
    }

    //@ requires l.size() == 1;
    public static void iteratorNext(List<Integer> l) {
        Iterator<Integer> it = l.iterator();
        if (it.hasNext()) {
            it.next();
            //@ check l.size() == 1; // OK: only remove changes the list
        }
    }
}
