// As gitbug1571: anonymous classes, and superclass constructors with another enclosing instance
public class TestJava {
    //@ spec_public
    private int k = 1;
    //@ public invariant k > 0;

    //@ public normal_behavior
    //@ pure
    public TestJava() { }

    public class In {
        //@ public normal_behavior
        //@   ensures k > 0;
        //@ pure
        public In() { }
    }
    public class One {
        //@ public normal_behavior
        //@ pure
        public One(int i) { }
    }
    public class Arg extends One {
        public Arg() { super(breaksOuter()); } // ERROR - the argument breaks the invariant
        public Arg(int i) { super(i); } // OK
        public Arg(boolean b) { this(breaksOuter()); } // ERROR
    }
    //@ private normal_behavior
    //@   assignable k;
    //@   ensures k == -1;
    //@ helper
    private int breaksOuter() { k = -1; return 0; }

    public void anonymous() {
        k = -1;
        Object o = new Object() { }; // OK - its constructor does not need the invariant
        //@ check k == -1; // OK
        //@ check false; // ERROR
        k = 1;
    }
    public void anonymousFields() {
        k = -1;
        Object o = new Object() { int f = 5; }; // OK
        //@ check k == -1; // OK
        //@ check false; // ERROR
        k = 1;
    }
    public TestJava(int i) {
        k = 0;
        Runnable r = new Runnable() { // OK
            //@ also public normal_behavior
            //@   assignable \nothing;
            public void run() {
                //@ check k > 0; // OK
            }
        };
        k = 1;
    }
    public void anonymousIn() {
        k = -1;
        In in = new In() { }; // ERROR - needed by In()
        k = 1;
    }
    //@ requires p != this;
    public void anonymousQualified(TestJava p) {
        k = -1;
        In in = p.new In() { }; // OK - the invariant of p holds
        k = 1;
        p.k = -1;
        In in2 = p.new In() { }; // ERROR
        p.k = 1;
    }
}
class Other {
    static class Foreign extends TestJava.In {
        //@ public normal_behavior
        //@ pure
        public Foreign(TestJava p) { p.super(); } // OK - the invariant of a parameter
        //@ public normal_behavior
        //@ pure
        public Foreign(Holder h) { h.t.super(); } // ERROR - the invariant of a parameter's field is not in the default set
    }
    static class Holder {
        public TestJava t = new TestJava();
    }
}
