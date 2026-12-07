public class RefiningClauses {
    int m(int i) {
        lp: while (i > 0) {
            //@ refining
            //@   returns \result > 0;
            //@   throws;
            //@   breaks lp: i > 0;
            //@   continues;
            { if (i > 5) return i; i--; }
        }
        return 0;
    }
}
