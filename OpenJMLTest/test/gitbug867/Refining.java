// #867: returns, throws, breaks and continues clauses of refining statements are checked by ESC
public class Refining {

    // Each exit satisfies its clause; the code after the loop relies only on the clauses
    //@ requires a != null;
    //@ ensures \result >= -1;
    public static int find(int[] a, int x) {
        int k = 0;
        //@ loop_invariant 0 <= k <= a.length;
        //@ loop_decreases a.length - k;
        while (k < a.length) {
            //@ refining
            //@   returns k == \old(k) && \result == k && a[k] == x;
            //@   breaks k == \old(k) && a[k] < 0;
            //@   continues k == \old(k) + 1 && a[k-1] != x;
            //@   ensures false;
            {
                if (a[k] == x) return k;
                if (a[k] < 0) break;
                k++;
                continue;
            }
        }
        //@ assert k == a.length || a[k] < 0;
        return -1;
    }

    // The thrown exception does not satisfy the throws clause
    //@ signals_only IllegalArgumentException;
    public static void check(int i) {
        //@ refining
        //@   throws (IllegalArgumentException e) i < -1;
        { if (i < 0) throw new IllegalArgumentException(); }
    }
}
