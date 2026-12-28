import java.util.*;

// Specs of the Queue and Deque methods, on ArrayDeque and LinkedList (#1351)
public class TestJava {

    // On an empty deque these return null; each assert is false and must be reported

    static void pollArray()          { new ArrayDeque<String>().poll();      assert false; } // ERROR
    static void pollFirstArray()     { new ArrayDeque<String>().pollFirst(); assert false; } // ERROR
    static void pollLastArray()      { new ArrayDeque<String>().pollLast();  assert false; } // ERROR
    static void peekArray()          { new ArrayDeque<String>().peek();      assert false; } // ERROR
    static void peekFirstArray()     { new ArrayDeque<String>().peekFirst(); assert false; } // ERROR
    static void peekLastArray()      { new ArrayDeque<String>().peekLast();  assert false; } // ERROR

    static void pollLinked()         { new LinkedList<String>().poll();      assert false; } // ERROR
    static void pollFirstLinked()    { new LinkedList<String>().pollFirst(); assert false; } // ERROR
    static void pollLastLinked()     { new LinkedList<String>().pollLast();  assert false; } // ERROR
    static void peekLinked()         { new LinkedList<String>().peek();      assert false; } // ERROR
    static void peekFirstLinked()    { new LinkedList<String>().peekFirst(); assert false; } // ERROR
    static void peekLastLinked()     { new LinkedList<String>().peekLast();  assert false; } // ERROR

    static void control()            { new ArrayDeque<String>().size();      assert false; } // ERROR

    // These calls are legal and return true

    static void offerArray()         { boolean b = new ArrayDeque<Integer>().offer(1);      assert b; }
    static void offerFirstArray()    { boolean b = new ArrayDeque<Integer>().offerFirst(1); assert b; }
    static void offerLastArray()     { boolean b = new ArrayDeque<Integer>().offerLast(1);  assert b; }

    static void offerLinked()        { boolean b = new LinkedList<Integer>().offer(1);      assert b; }
    static void offerFirstLinked()   { boolean b = new LinkedList<Integer>().offerFirst(1); assert b; }
    static void offerLastLinked()    { boolean b = new LinkedList<Integer>().offerLast(1);  assert b; }

    // The specs of offer are not vacuous: each assert is false and must be reported

    static void offerArrayBad()      { new ArrayDeque<Integer>().offer(1);      assert false; } // ERROR
    static void offerFirstArrayBad() { new ArrayDeque<Integer>().offerFirst(1); assert false; } // ERROR
    static void offerLastArrayBad()  { new ArrayDeque<Integer>().offerLast(1);  assert false; } // ERROR

    static void offerLinkedBad()      { new LinkedList<Integer>().offer(1);      assert false; } // ERROR
    static void offerFirstLinkedBad() { new LinkedList<Integer>().offerFirst(1); assert false; } // ERROR
    static void offerLastLinkedBad()  { new LinkedList<Integer>().offerLast(1);  assert false; } // ERROR
}
