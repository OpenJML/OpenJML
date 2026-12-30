import java.util.ArrayDeque;

// Tests of the stack, queue and deque methods of ArrayDeque
public class TestArrayDeque {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        stack();
        queue();
        ends();
        pollFirst();
        pollLast();
        emptyNull();
        emptyExceptions();
        emptyExceptions2();
        symbolic(new ArrayDeque<Integer>(java.util.Arrays.asList(5, 6, 7)), 8);
        removeFirstOccurrence(1, 2);
        removeLastOccurrence(1, 2);
        removeAbsent(1);
        clear();
        wrong_pushOrder();
        wrong_queueOrder();
        wrong_pollLast();
        wrong_peekRemoves();
        wrong_pollEmpty();
        try {
            wrong_popEmpty();
        } catch (RuntimeException e) {
            System.out.println("CAUGHT " + e.getClass().getSimpleName());
        }
        try {
            wrong_elementEmpty();
        } catch (RuntimeException e) {
            System.out.println("CAUGHT " + e.getClass().getSimpleName());
        }
        wrong_removeOccurrence(1);
        nullElement(null);
        try {
            wrong_pushNull(null);
        } catch (RuntimeException e) {
            System.out.println("CAUGHT " + e.getClass().getSimpleName());
        }
        System.out.println("DONE");
    }

    public static void stack() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.push(1);
        a.push(2);
        //@ check a.size() == 2;
        int r = a.peek();
        //@ check r == 2;
        r = a.pop();
        //@ check r == 2;
        r = a.pop();
        //@ check r == 1;
        //@ check a.isEmpty();
    }

    public static void queue() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.offer(1);
        a.add(2);
        int r = a.element();
        //@ check r == 1;
        r = a.poll();
        //@ check r == 1;
        r = a.remove();
        //@ check r == 2;
        //@ check a.isEmpty();
    }

    public static void ends() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.addFirst(2);
        a.addFirst(1);
        a.addLast(3);
        //@ check a.size() == 3;
        int r = a.peekFirst();
        //@ check r == 1;
        r = a.peekLast();
        //@ check r == 3;
        r = a.getFirst();
        //@ check r == 1;
        r = a.getLast();
        //@ check r == 3;
    }

    public static void pollFirst() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.offerFirst(2);
        a.offerFirst(1);
        int r = a.pollFirst();
        //@ check r == 1;
        r = a.removeFirst();
        //@ check r == 2;
        //@ check a.isEmpty();
    }

    public static void pollLast() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.offerLast(1);
        a.offerLast(2);
        int r = a.pollLast();
        //@ check r == 2;
        r = a.removeLast();
        //@ check r == 1;
        //@ check a.isEmpty();
    }

    public static void emptyNull() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        /*@ nullable */ Integer r = a.peek();
        //@ check r == null;
        r = a.peekFirst();
        //@ check r == null;
        r = a.peekLast();
        //@ check r == null;
        r = a.poll();
        //@ check r == null;
        r = a.pollFirst();
        //@ check r == null;
        r = a.pollLast();
        //@ check r == null;
        //@ check a.isEmpty();
    }

    public static void emptyExceptions() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        try {
            a.pop();
            //@ unreachable;
        } catch (java.util.NoSuchElementException e) {
        }
        try {
            a.element();
            //@ unreachable;
        } catch (java.util.NoSuchElementException e) {
        }
        try {
            a.remove();
            //@ unreachable;
        } catch (java.util.NoSuchElementException e) {
        }
    }

    public static void emptyExceptions2() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        try {
            a.getLast();
            //@ unreachable;
        } catch (java.util.NoSuchElementException e) {
        }
        try {
            a.removeFirst();
            //@ unreachable;
        } catch (java.util.NoSuchElementException e) {
        }
        try {
            a.removeLast();
            //@ unreachable;
        } catch (java.util.NoSuchElementException e) {
        }
    }

    //@ requires 0 < a.size() < 1000;
    public static void symbolic(ArrayDeque<Integer> a, Integer e) {
        int n = a.size();
        Integer last = a.peekLast();
        a.push(e);
        //@ check a.size() == n + 1;
        //@ check a.peekLast() == last;
        Integer r = a.pop();
        //@ check r == e;
        //@ check a.size() == n;
    }

    public static void removeFirstOccurrence(Integer x, Integer y) {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.addLast(x);
        a.addLast(y);
        boolean b = a.removeFirstOccurrence(x);
        //@ check b;
        //@ check a.size() == 1;
        //@ check a.peekFirst() == y;
    }

    public static void removeLastOccurrence(Integer x, Integer y) {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.addLast(y);
        a.addLast(x);
        boolean b = a.removeLastOccurrence(x);
        //@ check b;
        //@ check a.size() == 1;
        //@ check a.peekFirst() == y;
    }

    public static void removeAbsent(Integer x) {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        boolean b = a.removeFirstOccurrence(x);
        //@ check !b;
        b = a.removeLastOccurrence(x);
        //@ check !b;
        b = a.remove(x);
        //@ check !b;
        //@ check a.isEmpty();
    }

    public static void clear() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.addLast(1);
        a.addLast(2);
        a.clear();
        //@ check a.isEmpty();
    }

    public static void wrong_pushOrder() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.push(1);
        a.push(2);
        int r = a.pop();
        //@ check r == 1;
    }

    public static void wrong_queueOrder() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.offer(1);
        a.offer(2);
        int r = a.poll();
        //@ check r == 2;
    }

    public static void wrong_pollLast() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.addLast(1);
        a.addLast(2);
        int r = a.pollLast();
        //@ check r == 1;
    }

    public static void wrong_peekRemoves() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.addLast(1);
        a.addLast(2);
        a.peekFirst();
        //@ check a.size() == 1;
    }

    public static void wrong_pollEmpty() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        /*@ nullable */ Integer r = a.poll();
        //@ check r != null;
    }

    public static void wrong_popEmpty() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.pop();
    }

    public static void wrong_elementEmpty() {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.element();
    }

    public static void wrong_removeOccurrence(Integer x) {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.addLast(x);
        boolean b = a.removeFirstOccurrence(x);
        //@ check !b;
    }

    //@ requires e == null;
    public static void nullElement(/*@ nullable */ Integer e) {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        try {
            a.push(e);
            //@ unreachable;
        } catch (NullPointerException x) {
        }
        try {
            a.offer(e);
            //@ unreachable;
        } catch (NullPointerException x) {
        }
    }

    public static void wrong_pushNull(/*@ nullable */ Integer e) {
        ArrayDeque<Integer> a = new ArrayDeque<Integer>();
        a.push(e);
    }
}
