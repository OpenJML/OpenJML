// #1098: v and count have no represents clause, so RAC skips each statement and clause that reads them, with a
// warning. The other checks and the program's own statements are kept: each method's false claim about n is reported.
public class A implements I {
    //@ public model static int count;
    public int n = 0;

    //@ ensures count == 0;
    //@ ensures n == 1; // false
    public void ensures_() { }

    // The clause is inherited from I
    public void inherited() { }

    public void statements() {
        //@ assume v == 0;
        //@ assert v == 0;
        //@ check n == 0 && v == 0;
        //@ print v;
        Runnable r = () -> {
            //@ check v == 0;
            System.out.println("lambda");
        };
        r.run();
        //@ check n == 2; // false
    }

    public void refiningNormal() {
        //@ refining
        //@   requires v == 0;
        //@   requires n == 3; // false
        //@   ensures v == 0;
        //@   ensures n == 4; // false
        { n = 0; System.out.println("refined"); }
    }

    public int refiningReturn() {
        //@ refining
        //@   returns v == 0;
        { return 7; }
    }

    public void refiningThrow() {
        //@ refining
        //@   signals (RuntimeException e) v == 0;
        { throw new IllegalStateException(); }
    }

    public static void main(String... args) {
        A a = new A();
        a.ensures_();
        a.inherited();
        a.statements();
        a.refiningNormal();
        System.out.println(a.refiningReturn());
        try { a.refiningThrow(); } catch (IllegalStateException e) { System.out.println("threw"); }
        new B().m();
        System.out.println("END");
    }
}

interface I {
    //@ public model instance int v;

    //@ ensures v == 0;
    public void inherited();
}

class B implements I {
    public int k = 0;
    //@ public invariant v == 0;
    //@ public invariant k == 0; // false after m()
    //@ public static invariant A.count == 0;
    //@ public initially v == 0;
    //@ public initially k == 1; // false

    public void inherited() { }
    public void m() { k = 5; }
}
