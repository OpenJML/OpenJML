// A specification case whose precondition is literally false at a call is skipped, including its old clauses;
// RAC crashed on uses of the old variable in the case's other clauses
public class TestJava {

    //@ public normal_behavior
    //@   requires k == 0;
    //@   ensures \result == 0;
    //@ also public normal_behavior
    //@   requires k != 0;
    //@   old int t = k + 1;
    //@   ensures \result == t;
    public static int inc(int k) { return k == 0 ? 0 : k == 5 ? 5 : k + 1; }

    //@ public normal_behavior
    //@   requires k == 0;
    //@ also public exceptional_behavior
    //@   requires k != 0;
    //@   old int t = k + 1;
    //@   signals (IllegalArgumentException e) t == 3;
    //@   signals_only IllegalArgumentException;
    public static void exc(int k) { if (k != 0) throw new IllegalArgumentException(); }

    //@ public normal_behavior
    //@   requires k != 0;
    //@   old int t = k + 1;
    //@   ensures \result == t;
    public static int nonzero(int k) { return k + 1; }

    //@ skipesc
    public static void main(String... args) {
        inc(0);
        inc(1);
        inc(5); // ERROR: postcondition
        exc(0);
        try { exc(2); } catch (IllegalArgumentException e) { System.out.println("caught"); }
        try { exc(3); } catch (IllegalArgumentException e) { System.out.println("caught"); } // ERROR: signals clause
        nonzero(1);
        nonzero(0); // ERROR: precondition
        System.out.println("DONE");
    }
}
