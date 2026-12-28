import java.util.*;

// The specs of the Queue and Deque methods that remove an end element: the result, and the position of the others (#1351)
public class TestJava {

    static void poll(Queue<String> d) {
        if (d.size() != 3) return;
        //@ ghost \seq<String> old = d.values;
        String s = d.poll();
        //@ check s == old[0] && d.values.length == 2;
        //@ check d.values[0] == old[1] && d.values[1] == old[2];
    }

    static void remove(Queue<String> d) {
        if (d.size() != 3) return;
        //@ ghost \seq<String> old = d.values;
        String s = d.remove();
        //@ check s == old[0] && d.values.length == 2;
        //@ check d.values[0] == old[1] && d.values[1] == old[2];
    }

    static void pollFirst(Deque<String> d) {
        if (d.size() != 3) return;
        //@ ghost \seq<String> old = d.values;
        String s = d.pollFirst();
        //@ check s == old[0] && d.values.length == 2;
        //@ check d.values[0] == old[1] && d.values[1] == old[2];
    }

    static void removeFirst(Deque<String> d) {
        if (d.size() != 3) return;
        //@ ghost \seq<String> old = d.values;
        String s = d.removeFirst();
        //@ check s == old[0] && d.values.length == 2;
        //@ check d.values[0] == old[1] && d.values[1] == old[2];
    }

    static void pop(Deque<String> d) {
        if (d.size() != 3) return;
        //@ ghost \seq<String> old = d.values;
        String s = d.pop();
        //@ check s == old[0] && d.values.length == 2;
        //@ check d.values[0] == old[1] && d.values[1] == old[2];
    }

    static void pollLast(Deque<String> d) {
        if (d.size() != 3) return;
        //@ ghost \seq<String> old = d.values;
        String s = d.pollLast();
        //@ check s == old[2] && d.values.length == 2;
        //@ check d.values[0] == old[0] && d.values[1] == old[1];
    }

    static void removeLast(Deque<String> d) {
        if (d.size() != 3) return;
        //@ ghost \seq<String> old = d.values;
        String s = d.removeLast();
        //@ check s == old[2] && d.values.length == 2;
        //@ check d.values[0] == old[0] && d.values[1] == old[1];
    }

    static void fifoArrayDeque() {
        ArrayDeque<String> d = new ArrayDeque<>();
        d.offer("a");
        d.offer("b");
        assert d.poll() == "a";
        assert d.poll() == "b";
        assert d.poll() == null;
    }

    static void lifoArrayDeque() {
        ArrayDeque<String> d = new ArrayDeque<>();
        d.push("a");
        d.push("b");
        assert d.pop() == "b";
        assert d.pop() == "a";
        assert d.isEmpty();
    }

    static void fifoLinkedList() {
        LinkedList<String> d = new LinkedList<>();
        d.offer("a");
        d.offer("b");
        assert d.poll() == "a";
        assert d.poll() == "b";
        assert d.poll() == null;
    }

    static void lifoLinkedList() {
        LinkedList<String> d = new LinkedList<>();
        d.push("a");
        d.push("b");
        assert d.pop() == "b";
        assert d.pop() == "a";
        assert d.isEmpty();
    }

    // The specs are not contradictory: each assert is false and must be reported

    static void pollBad(Queue<String> d) {
        if (d.isEmpty()) return;
        d.poll();
        assert false; // ERROR
    }

    static void removeBad(Queue<String> d) {
        if (d.isEmpty()) return;
        d.remove();
        assert false; // ERROR
    }

    static void pollFirstBad(Deque<String> d) {
        if (d.isEmpty()) return;
        d.pollFirst();
        assert false; // ERROR
    }

    static void removeFirstBad(Deque<String> d) {
        if (d.isEmpty()) return;
        d.removeFirst();
        assert false; // ERROR
    }

    static void popBad(Deque<String> d) {
        if (d.isEmpty()) return;
        d.pop();
        assert false; // ERROR
    }

    static void pollLastBad(Deque<String> d) {
        if (d.isEmpty()) return;
        d.pollLast();
        assert false; // ERROR
    }

    static void removeLastBad(Deque<String> d) {
        if (d.isEmpty()) return;
        d.removeLast();
        assert false; // ERROR
    }
}
