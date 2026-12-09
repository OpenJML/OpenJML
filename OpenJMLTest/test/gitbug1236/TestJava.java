// A constructor may write the fields of the object it constructs, but writes to other objects are frame-checked (#1236)
public class TestJava {
    public int f;
    public static int s;

    //@ requires other != null;
    //@ assignable \nothing;
    public TestJava(TestJava other) {
        other.f = 1; // ERROR
    }

    //@ requires other != null;
    //@ assignable \nothing;
    public TestJava(TestJava other, int k) {
        other.f += 0; // ERROR
    }

    //@ assignable \nothing;
    public TestJava(int k) {
        f = 1;
        this.f = 2;
        f += 0;
        this.f += 0;
    }

    //@ assignable \nothing;
    public TestJava(boolean b) {
        TestJava t = new TestJava(0);
        t.f = 3;
        t.f += 0;
    }

    //@ assignable \nothing;
    public TestJava(long k) {
        s = 1; // ERROR
    }

    public class Inner {
        public int g;

        //@ assignable \nothing;
        public Inner() {
            f = 5; // ERROR: writes TestJava.this.f
        }

        //@ assignable \nothing;
        public Inner(int k) {
            g = 1;
            this.g = 2;
            g += 0;
        }
    }
}
