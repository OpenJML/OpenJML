// A local variable written in a loop must be in each of its loop frame clauses (#1414)
public class TestJava {
    public int f;

    public void local() {
        int k = 0;
        //@ loop_invariant 0 <= i <= 3;
        //@ loop_writes i, f;
        //@ loop_writes i, f, k;
        for (int i = 0; i < 3; i++) { k = i; } // ERROR
    }
}
