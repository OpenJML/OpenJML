import java.util.ArrayList;

// #1341: on a path that leaves the method from an earlier heap than the fall-through path, the exit checks
// still know the specs of the pure methods they call, also inside quantifiers.
public class R<E> {
    //@ spec_public
    private final /*@ non_null @*/ ArrayList<E> list = new ArrayList<E>();
    //@ public invariant \forall int i; 0 <= i < list.size(); list.get(i) != null;
    //@ spec_public
    private int pos = 1;

    //@ requires pos < 100;
    public void earlyReturn() {
        if (atSeven()) return;
        pos++;
    }

    //@ requires pos < 100;
    public void earlyReturnBoolean(boolean b) {
        if (b) return;
        pos++;
    }

    //@ requires pos < 100;
    //@ signals (RuntimeException e) \forall int i; 0 <= i < list.size(); list.get(i) != null;
    public void earlyThrow(boolean b) {
        if (b) throw new RuntimeException();
        pos++;
    }

    //@ requires pos < 100;
    //@ ensures \result == \old(list.size());
    public int returnAfterChange(boolean b) {
        pos++;
        if (b) return list.size();
        pos++;
        return list.size();
    }

    //@ requires pos < 100;
    //@ ensures \forall int i; 0 <= i < list.size(); list.get(i) == null; // ERROR: the invariant says the opposite
    public void stillWrong(boolean b) {
        if (b) return;
        pos++;
    }

    // The exit heap is linked to each earlier heap only on the paths that end in it
    //@ requires pos < 100;
    //@ ensures b ==> getPos() == \old(getPos());
    public void unchangedOnReturn(boolean b) {
        if (b) return;
        pos++;
    }

    //@ requires pos < 100;
    //@ ensures getPos() == \old(getPos()); // ERROR: pos changes when !b
    public void changedOnFallThrough(boolean b) {
        if (b) return;
        pos++;
    }

    // Joins inside the body: the end of a labeled block left by a break, a catch block, the code after a try
    //@ requires pos < 100;
    public void labeledBreak(boolean b) {
        lab: {
            if (b) break lab;
            pos++;
        }
        //@ assert \forall int i; 0 <= i < list.size(); list.get(i) != null;
    }

    //@ requires pos < 100;
    public void tryCatch(boolean b) {
        try {
            if (b) throw new RuntimeException();
            pos++;
        } catch (RuntimeException e) {
            //@ assert \forall int i; 0 <= i < list.size(); list.get(i) != null;
        }
        //@ assert \forall int i; 0 <= i < list.size(); list.get(i) != null;
    }

    //@ requires pos < 100;
    public void tryFinally(boolean b) {
        try {
            if (b) return;
            pos++;
        } finally {
            //@ assert \forall int i; 0 <= i < list.size(); list.get(i) != null;
        }
    }

    // In a quantifier the value of getPos() comes from the heap the exception left from
    //@ requires pos < 100;
    public void catchValue(boolean b) {
        int p0 = pos;
        try {
            pos++;
            if (b) throw new RuntimeException();
            pos++;
        } catch (RuntimeException e) {
            //@ assert \forall int i; i == 0; getPos() == p0 + 1;
        }
    }

    //@ requires pos < 100;
    public void catchValueWrong(boolean b) {
        int p0 = pos;
        try {
            pos++;
            if (b) throw new RuntimeException();
            pos++;
        } catch (RuntimeException e) {
            //@ assert \forall int i; i == 0; getPos() == p0 + 2; // ERROR: the exception leaves after one increment
        }
    }

    //@ spec_pure
    public boolean atSeven() { return pos == 7; }

    //@ public normal_behavior
    //@   reads pos;
    //@   ensures \result == pos;
    //@ spec_pure
    public int getPos() { return pos; }
}
