// An infeasible feasibility check makes the method result INFEASIBLE, whatever its key (the 'if' check's
// description does not contain "if", which once left the result as verified). Run with --check-feasibility=if.
public class Test {
    int j;

    //@ requires i > 0;
    public void mif(int i) {
        if (i < 0) { j = 1; } // then branch infeasible
    }

    //@ requires i > 0;
    public void mok(int i) {
        if (i > 1) { j = 1; } else { j = 2; }
    }
}
