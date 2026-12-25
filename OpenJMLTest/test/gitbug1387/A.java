// Issue #1387: _a, _s and _n have no represents clause, so RAC skips the clauses that read them, and the
// implicit check that they are non-null. The other clauses are still checked.
public class A {
    //@ public model String _a;
    //@ public static model String _s;
    //@ public model nullable String _n;
    //@ public static model pure helper boolean ok(nullable String s);

    // The clause is skipped both on exit from the method and at the call
    //@ public behavior
    //@   signals_only IllegalStateException;
    //@   signals (IllegalStateException) !ok(_a);
    //@   signals (IllegalStateException e) !ok(_n);
    public void instance(boolean b) {
        if (b) throw new IllegalStateException();
    }

    //@ public behavior
    //@   signals_only IllegalStateException;
    //@   signals (IllegalStateException e) !ok(_s);
    public static void stat(boolean b) {
        if (b) throw new IllegalStateException();
    }

    // The clauses before and after the skipped one are checked
    //@ public behavior
    //@   ensures i != 1;
    //@   signals_only IllegalStateException;
    //@   signals (IllegalStateException e) i != 2;
    //@   signals (IllegalStateException e) !ok(_a);
    //@   signals (IllegalStateException e) i != 3;
    public void others(int i) {
        if (i > 1) throw new IllegalStateException();
    }

    // No clause reads a model field
    public void plain() {}

    public static void main(String... args) {
        B.calls();
        new C().m();
        System.out.println("END");
    }
}

class B {
    static void calls() {
        A a = new A();
        a.plain();
        a.instance(false);
        A.stat(false);
        try { a.instance(true); } catch (IllegalStateException e) { System.out.println("instance"); }
        try { A.stat(true); } catch (IllegalStateException e) { System.out.println("stat"); }
        for (int i = 0; i < 5; i++) {
            System.out.println("others " + i);
            try { a.others(i); } catch (IllegalStateException e) { System.out.println("threw"); }
        }
    }
}

// Model fields with a representation are still checked: _t is null
class C {
    static String s = "x"; //@ in _s;
    //@ public static model String _s;
    //@ private static represents _s = s;
    /*@ nullable */ String t = null; //@ in _t;
    //@ public model String _t;
    //@ private represents _t = t;

    public void m() {}
}
