// Feasibility checks with loop splits (#853): split A (loop body) does not reach the code after the loop,
// so has no exit check unless the body can exit; split B (loop exit) has no loop-body check.
// Run with --check-feasibility=exit,loopcondition; no check should be infeasible.
public class Test {

    public void dowhile() {
        int i = 2;
        //@ loop_invariant i >= 0 && (\count == 0 ==> i > 0);
        //@ split
        do { --i; } while (i > 0);
    }

    public int whileloop() {
        int i = 2;
        //@ loop_invariant i >= 0;
        //@ split
        while (i > 0) { --i; }
        return i;
    }

    public int forloop() {
        int j = 0;
        //@ loop_invariant 0 <= i <= 2;
        //@ loop_invariant j == 2 - i;
        //@ split
        for (int i = 2; i > 0; i--) { j++; }
        return j;
    }

    public int foreach(int[] a) {
        int j = 0;
        //@ loop_invariant j == \count && 0 <= \count <= a.length;
        //@ split
        for (int k: a) { j++; }
        return j;
    }

    // The loop body can return, so split A keeps a (feasible) exit check
    public int bodyreturns(int k) {
        int i = 2;
        //@ loop_invariant i >= 0;
        //@ split
        while (i > 0) { if (k == i) return 7; --i; }
        return i;
    }
}
