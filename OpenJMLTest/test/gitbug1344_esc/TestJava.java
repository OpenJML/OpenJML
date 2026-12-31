// The enclosing instance of an anonymous class in a field initializer (#1344); the same classes in methods, for comparison
public class TestJava {
    public int k = 3;
    //@ public invariant k > 0;

    public TestJava() { }

    static abstract class S {
        //@ public behavior
        //@   assignable \everything;
        public abstract int get();
    }

    S names = new S() {
        public int get() {
            //@ assert k == TestJava.this.k;
            return k;
        }
    };

    S namesInMethod() {
        return new S() {
            public int get() {
                //@ assert k == TestJava.this.k;
                return k;
            }
        };
    }

    S write = new S() {
        public int get() {
            k = 5;
            //@ assert TestJava.this.k == 5;
            return k;
        }
    };

    // The invariant of the enclosing instance is checked at the end
    S wrong_invariant = new S() {
        public int get() {
            k = -1;
            return 0;
        }
    };

    S wrong_invariantInMethod() {
        return new S() {
            public int get() {
                k = -1;
                return 0;
            }
        };
    }

    S wrong_assert = new S() {
        public int get() {
            //@ assert TestJava.this.k == 5;
            return k;
        }
    };
}
