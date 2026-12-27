// #1392: a spec_pure (or stronger) method is deterministic, so a reference result is not fresh (JML RM): ESC checks
// that in its body (PossiblyFreshReturn) and assumes it where it is called. A pure method may return a fresh object.
import java.util.TreeSet;

class Node {
    public /*@ nullable */ Node next;

    //@ spec_pure
    public /*@ nullable */ Node getNext() { return next; }            // a field of this

    //@ spec_pure
    public static /*@ nullable */ Node nextOf(Node n) { return n.next; }   // a field of a parameter

    //@ spec_pure
    public /*@ nullable */ Node nextNext() { return next == null ? null : next.getNext(); }   // a spec_pure result

    //@ spec_pure
    public Node self() { return this; }

    //@ spec_pure
    public Object arg(Object o) { return o; }

    //@ spec_pure
    public Object fresh() { return new Object(); }   // reported

    //@ pure
    public Object freshPure() { return new Object(); }
}

public class TestJava {
    // At a call site the result of a spec_pure callee existed before the call
    public void caller(Node n) {
        /*@ nullable */ Node r = n.getNext();
        //@ check !\fresh(r);
    }

    //@ ensures !\fresh(\result);
    public /*@ nullable */ Node viaCall(Node n) { return n.getNext(); }

    // ... also for a library method made spec_pure in #1392
    public void library(TreeSet<Object> s) {
        if (!s.isEmpty()) {
            Object f = s.first();
            //@ check !\fresh(f);
        }
    }

    // A pure callee's result may be fresh
    public void callerPure(Node n) {
        Object r = n.freshPure();
        //@ check !\fresh(r);   // reported
    }
}
