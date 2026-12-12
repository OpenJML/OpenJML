// In a constructor, callee frames and reads of fields named by a bare identifier are frame-checked;
// the fields of the object under construction are still allowed (#1262)
public class TestJava {
    public int x;
    public static int s;

    //@ requires other != null;
    //@ assignable \nothing;
    public TestJava(TestJava other) {
        other.setX(); // ERROR: other.x
    }

    //@ assignable \nothing;
    public TestJava(int k) {
        setS(); // ERROR: s
    }

    //@ accessible \nothing;
    public TestJava(long k) {
        int j = s; // ERROR: reads s
    }

    //@ assignable \nothing;
    public TestJava(boolean b) {
        setX();
        this.setX();
    }

    //@ assignable \nothing;
    //@ accessible \nothing;
    public TestJava(short k) {
        x = 1;
        int j = x;
        j = this.x;
    }

    //@ assignable \nothing;
    public TestJava(char c) {
        this(true);
    }

    //@ assignable x;
    public void setX() { x = 1; }

    //@ assignable s;
    public static void setS() { s = 1; }

    public class Inner {
        public int z;

        //@ accessible \nothing;
        public Inner() {
            int j = x; // ERROR: reads TestJava.this.x
        }

        //@ assignable \nothing;
        //@ accessible \nothing;
        public Inner(int k) {
            z = k;
            int j = z;
        }

        // the frame's x is TestJava.this.x, the field written (#1321)
        //@ assignable x;
        public void setOuterX() { x = 1; }

        //@ assignable \nothing;
        public Inner(long k) {
            setOuterX(); // ERROR: TestJava.this.x
        }
    }

    public static class Sub extends TestJava {
        //@ assignable \nothing;
        public Sub() {
            super(true);
        }
    }
}
