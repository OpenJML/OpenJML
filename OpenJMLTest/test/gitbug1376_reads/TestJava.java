// The value of a pure method over a write: a simple name of a field of the enclosing class, read by a method of the inner class or
// written in it, is about the enclosing instance (#1376)
public class TestJava {
    public int v;
    public int w;

    //@ reads v;
    //@ pure
    //@ skipesc
    public int own() { return v; }

    public class Inner {
        //@ reads v;
        //@ pure
        //@ skipesc
        public int q() { return v; }

        //@ assignable v;
        //@ skipesc
        public void set() { v = 1; }

        public void assigned() {
            int k = own();
            v = 1;
            //@ check own() == k; // ERROR
        }
        public void havocked() {
            int k = own();
            //@ havoc v;
            //@ check own() == k; // ERROR
        }
        public void other() {
            int k = own();
            w = 1;
            //@ check own() == k; // OK
            //@ check false; // ERROR
        }
    }

    public void read(Inner i) {
        int k = i.q();
        v = 1;
        //@ check i.q() == k; // ERROR
    }
    public void called(Inner i) {
        int k = own();
        i.set();
        //@ check own() == k; // ERROR
    }
    public void readAndCalled(Inner i) {
        int k = i.q();
        i.set();
        //@ check i.q() == k; // ERROR
    }
    //@ requires p != q;
    public static void otherInstance(TestJava p, TestJava q) {
        Inner i = p.new Inner();
        int k = i.q();
        int o = q.own();
        q.v = 1;
        //@ check i.q() == k; // OK
        i.set();
        //@ check q.v == 1; // OK
        //@ check i.q() == k; // ERROR
    }
    //@ requires p != q;
    public static void otherCalled(TestJava p, TestJava q) {
        Inner i = p.new Inner();
        int k = q.own();
        i.set();
        //@ check q.own() == k; // OK
        //@ check false; // ERROR
    }
}
