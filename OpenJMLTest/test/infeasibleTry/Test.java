// Feasibility checks in a try block: the code OpenJML synthesizes to throw implicit exceptions to the
// catch clauses gets no feasibility checks of its own; only the user's catch blocks are checked.
// Run with --check-feasibility=if,call,throw,catch.
public class Test {
    int j;

    // The catch is dead: j = 3 cannot throw
    public void deadcatch() {
        try { j = 3; } catch (RuntimeException e) { j = 2; }
    }

    // The catch is reachable: a may be empty
    public void livecatch(int[] a) {
        try { j = a[0]; } catch (ArrayIndexOutOfBoundsException e) { j = 1; }
    }
}
