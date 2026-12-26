// Issue #1396: _m has no represents clause, so RAC skips the requires clauses that read it. A case with a skipped
// requires clause is not checked, since RAC cannot tell whether it applies; its other requires clauses still count
// for the precondition of the method.
public class A {
    //@ public model nullable String _m;

    // The exception is not reported as violating the normal_behavior case, which may not apply
    //@ public normal_behavior
    //@   requires _m == null;
    //@ also public behavior
    //@   requires _m != null;
    //@   signals_only IllegalStateException;
    public void m(boolean b) { if (b) throw new IllegalStateException(); }

    // m(5): the first case may apply, but is not checked (its ensures false is not reported).
    // m(-1): no case applies, whatever _m is, so the precondition is reported
    //@ public normal_behavior
    //@   requires x > 0;
    //@   requires _m == null;
    //@   ensures false;
    //@ also public normal_behavior
    //@   requires x > 10;
    //@   ensures true;
    public void p(int x) { }

    public static void main(String... args) {
        try { new A().m(true); } catch (IllegalStateException e) { System.out.println("threw"); }
        new A().m(false);
        new A().p(5);
        new A().p(11);
        System.out.println("MID");
        new A().p(-1);
        System.out.println("END");
    }
}
