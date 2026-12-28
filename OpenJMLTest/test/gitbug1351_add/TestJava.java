import java.util.*;

// The specs of Deque.addFirst, addLast and push: the element added, and the position of the others (#1351)
public class TestJava {

    static void addFirst(Deque<String> d) {
        if (d.size() != 2) return;
        //@ ghost \seq<String> old = d.values;
        d.addFirst("a");
        //@ check d.values.length == 3 && d.values[0] == "a";
        //@ check d.values[1] == old[0] && d.values[2] == old[1];
    }

    static void push(Deque<String> d) {
        if (d.size() != 2) return;
        //@ ghost \seq<String> old = d.values;
        d.push("a");
        //@ check d.values.length == 3 && d.values[0] == "a";
        //@ check d.values[1] == old[0] && d.values[2] == old[1];
    }

    static void addLast(Deque<String> d) {
        if (d.size() != 2) return;
        //@ ghost \seq<String> old = d.values;
        d.addLast("a");
        //@ check d.values.length == 3 && d.values[2] == "a";
        //@ check d.values[0] == old[0] && d.values[1] == old[1];
    }

    static void array() {
        ArrayDeque<String> d = new ArrayDeque<>();
        d.addFirst("b");
        d.push("a");
        d.addLast("c");
        assert d.size() == 3;
        assert d.peekFirst() == "a";
        assert d.peekLast() == "c";
    }

    static void linked() {
        LinkedList<String> d = new LinkedList<>();
        d.addFirst("b");
        d.push("a");
        d.addLast("c");
        assert d.size() == 3;
        assert d.peekFirst() == "a";
        assert d.peekLast() == "c";
    }

    // The specs are not contradictory: each assert is false and must be reported

    static void addFirstArrayBad()  { new ArrayDeque<String>().addFirst("a"); assert false; } // ERROR
    static void addLastArrayBad()   { new ArrayDeque<String>().addLast("a");  assert false; } // ERROR
    static void pushArrayBad()      { new ArrayDeque<String>().push("a");     assert false; } // ERROR
    static void addFirstLinkedBad() { new LinkedList<String>().addFirst("a"); assert false; } // ERROR
    static void addLastLinkedBad()  { new LinkedList<String>().addLast("a");  assert false; } // ERROR
    static void pushLinkedBad()     { new LinkedList<String>().push("a");     assert false; } // ERROR
    static void addFirstBad(Deque<String> d) { d.addFirst("a"); assert false; } // ERROR
    static void addLastBad(Deque<String> d)  { d.addLast("a");  assert false; } // ERROR
    static void pushBad(Deque<String> d)     { d.push("a");     assert false; } // ERROR
}
