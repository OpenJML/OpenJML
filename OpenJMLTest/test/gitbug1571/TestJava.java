// The invariants of an enclosing instance are in the default set of an inner class's methods and constructors (#1571)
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
        public In() { } // OK
        //@ public normal_behavior
        //@ pure helper
        private In(int i) { }
        //@ invariants TestJava.this;
        //@ public normal_behavior
        //@ pure
        public In(boolean b) { }
        //@ public normal_behavior
        //@ pure
        public In(In other) { this(); }

        public void uses() {
            //@ check k > 0; // OK
            //@ check false; // ERROR
        }
        //@ helper
        private void helper() {
            //@ check k > 0; // ERROR - not assumed by a helper
        }
        public void breaks() { // ERROR
            k = -1;
        }
        public class Deep {
            //@ public normal_behavior
            //@ pure
            public Deep() { }
            public void uses() {
                //@ check k > 0; // OK
            }
        }
    }
    public class Sub extends In {
        //@ public normal_behavior
        //@   ensures k > 0;
        //@ pure
        public Sub() { super(); } // OK
    }

    public void ok() {
        In in = new In();
        In.Deep d = in.new Deep();
        In a = new In() { };
        In s = new Sub();
        //@ check k > 0; // OK
        //@ check false; // ERROR
    }
    public void broken() {
        k = -1;
        In in = new In(); // ERROR
        k = 1;
    }
    public static void brokenQualified(TestJava p) {
        p.k = -1;
        In in = p.new In(); // ERROR
        p.k = 1;
    }
    public void brokenDeep(In in) {
        k = -1;
        In.Deep d = in.new Deep(); // ERROR - the instance around in might be this
        k = 1;
    }
    public void brokenSub() {
        k = -1;
        In in = new Sub(); // ERROR
        k = 1;
    }
    public void brokenClause() {
        k = -1;
        In in = new In(true); // ERROR
        k = 1;
    }
    public void brokenHelper() {
        k = -1;
        In in = new In(0); // OK - helper
        //@ check k == -1; // OK
        //@ check false; // ERROR
        k = 1;
    }
    public TestJava(int i) {
        k = 0;
        In in = new In(); // ERROR - the invariant does not hold yet
        k = 1;
    }
    public TestJava(boolean b) {
        k = 1;
        In in = new In(); // OK
    }
}
