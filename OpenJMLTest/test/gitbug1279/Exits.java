// Issue #1279: RAC of the reference manual examples of abrupt exits from a specified statement (as in gitbug867),
// plus variants whose specs are wrong. The correct examples report nothing and run as plain Java.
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
            //@   breaks a[k] < 0;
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

    public static void main(String... args) {
        System.out.println("find " + find(new int[]{4, 5, 6}, 5) + " " + find(new int[]{4, -1, 5}, 5) + " " + find(new int[]{4}, 5));
        step(true); step(false);
        System.out.println("count " + count);
        System.out.println("checked " + checked(3));
        try { checked(-3); } catch (IllegalArgumentException e) { System.out.println("checked threw"); }
        System.out.println("findWrong " + findWrong(new int[]{4, 5, 6}, 5) + " " + findWrong(new int[]{4, -1, 5}, 5));
        try { checkedWrong(-3); } catch (IllegalArgumentException e) { System.out.println("checkedWrong threw"); }
        System.out.println("END");
    }

    // as find, but the returns and breaks clauses are wrong
    public static int findWrong(int[] a, int x) {
        int k = 0;
        while (k < a.length) {
            //@ refining
            //@   returns \result == 0;
            //@   breaks a[k] > 0;
            //@   continues k == \old(k) + 1;
            //@   ensures false;
            {
                if (a[k] == x) return k;
                if (a[k] < 0) break;
                k++;
                continue;
            }
        }
        return -1;
    }

    // as checked, but the throws clause is wrong
    public static int checkedWrong(int i) {
        //@ refining
        //@   throws (IllegalArgumentException e) i > 0;
        //@   ensures i >= 0;
        {
            if (i < 0) throw new IllegalArgumentException();
        }
        return i;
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
