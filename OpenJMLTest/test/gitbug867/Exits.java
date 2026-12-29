// The examples of the JML reference manual, section on abrupt exits from a specified statement (#867); all verify
public class Exits {

    //@ requires a != null;
    //@ ensures \result == -1 || (0 <= \result < a.length && a[\result] == x);
    public static int find(int[] a, int x) {
        int k = 0;
        //@ loop_invariant 0 <= k <= a.length;
        //@ loop_decreases a.length - k;
        while (k < a.length) {
            //@ refining
            //@   returns 0 <= \result < a.length && a[\result] == x;
            //@   breaks k == \old(k) && a[k] < 0;
            //@   continues k == \old(k) + 1;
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

    public static int count;

    //@ requires count < Integer.MAX_VALUE;
    //@ assignable count;
    //@ ensures count == \old(count) + 1;
    public static void step(boolean done) {
        //@ refining
        //@   assignable count;
        //@   returns count == \old(count) + 1;
        //@   ensures count == \old(count) + 1;
        {
            try {
                if (done) return;
            } finally {
                count++;
            }
        }
    }

    //@ signals_only IllegalArgumentException;
    //@ signals (IllegalArgumentException e) i < 0;
    //@ ensures \result == i;
    public static int checked(int i) {
        //@ refining
        //@   throws (IllegalArgumentException e) i < 0;
        //@   ensures i >= 0;
        {
            if (i < 0) throw new IllegalArgumentException();
        }
        //@ assert i >= 0;
        return i;
    }
}
