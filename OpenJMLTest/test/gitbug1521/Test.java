import java.util.*;

// Only some queues add an element at the end (#1521)
public class Test {

    //@ requires q.values.length == 1 && q.values[0] == b;
    public static void priorityQueueOffer(PriorityQueue<String> q, String a, String b) {
        if (q.offer(a)) {
            //@ check q.size() == 2;
            //@ check q.peek() == b; // ERROR
        }
    }

    //@ requires q.values.length == 1 && q.values[0] == b;
    public static void priorityQueueAdd(PriorityQueue<String> q, String a, String b) {
        if (q.add(a)) {
            //@ check q.size() == 2;
            //@ check q.peek() == b; // ERROR
        }
    }

    //@ requires q.isEmpty();
    public static void priorityQueueEmpty(PriorityQueue<String> q, String a) {
        if (q.offer(a)) {
            //@ check q.peek() == a;
        }
    }

    //@ requires q.values.length == 1 && q.values[0] == b;
    public static void queueOffer(Queue<String> q, String a, String b) {
        if (q.offer(a)) {
            //@ check q.size() == 2;
            //@ check q.peek() == b; // ERROR
        }
    }

    //@ requires q.values.length == 1 && q.values[0] == b;
    public static void queueAdd(Queue<String> q, String a, String b) {
        if (q.add(a)) {
            //@ check q.size() == 2;
            //@ check q.peek() == b; // ERROR
        }
    }

    //@ requires q.isEmpty();
    public static void queueEmpty(Queue<String> q, String a) {
        if (q.offer(a)) {
            //@ check q.peek() == a;
        }
    }

    //@ requires q.values.length == 1 && q.values[0] == b;
    public static void dequeOffer(Deque<String> q, String a, String b) {
        if (q.offer(a)) {
            //@ check q.size() == 2;
            //@ check q.peek() == b;
        }
    }

    //@ requires q.values.length == 1 && q.values[0] == b;
    public static void dequeAdd(Deque<String> q, String a, String b) {
        if (q.add(a)) {
            //@ check q.size() == 2;
            //@ check q.peek() == b;
        }
    }

    //@ requires q.isEmpty();
    public static void dequeEmpty(Deque<String> q, String a) {
        if (q.offer(a)) {
            //@ check q.peek() == a;
        }
    }

    //@ requires q.values.length == 1 && q.values[0] == b;
    public static void arrayDequeOffer(ArrayDeque<String> q, String a, String b) {
        if (q.offer(a)) {
            //@ check q.size() == 2;
            //@ check q.peek() == b;
        }
    }

    //@ requires q.values.length == 1 && q.values[0] == b;
    public static void arrayDequeAdd(ArrayDeque<String> q, String a, String b) {
        if (q.add(a)) {
            //@ check q.size() == 2;
            //@ check q.peek() == b;
        }
    }

    //@ requires q.isEmpty();
    public static void arrayDequeEmpty(ArrayDeque<String> q, String a) {
        if (q.offer(a)) {
            //@ check q.peek() == a;
        }
    }

    //@ requires q.values.length == 1 && q.values[0] == b;
    public static void linkedListOffer(LinkedList<String> q, String a, String b) {
        if (q.offer(a)) {
            //@ check q.size() == 2;
            //@ check q.peek() == b;
        }
    }

    //@ requires q.values.length == 1 && q.values[0] == b;
    public static void linkedListAdd(LinkedList<String> q, String a, String b) {
        if (q.add(a)) {
            //@ check q.size() == 2;
            //@ check q.peek() == b;
        }
    }

    //@ requires q.isEmpty();
    public static void linkedListEmpty(LinkedList<String> q, String a) {
        if (q.offer(a)) {
            //@ check q.peek() == a;
        }
    }
}
