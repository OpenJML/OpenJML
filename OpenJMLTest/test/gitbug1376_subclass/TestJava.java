// An inner class's subclass in another outer class: the specifications inherited from the inner class are about the enclosing
// instance given by outer.super(), not the one of the subclass (#1376)
public class TestJava {
    public int v;

    public class Inner {
        //@ assignable v;
        //@ ensures v == 1;
        public void set() { v = 1; }
        //@ assignable TestJava.this.v;
        //@ ensures TestJava.this.v == 1;
        public void setq() { v = 1; }
        //@ requires v == 5;
        //@ assignable \nothing;
        public void needs5() { }
    }

    // The enclosing instance is that of the subclass
    public class Plain extends Inner {
        public void set() { v = 1; } // OK
    }
    public void plain(Plain p) {
        //@ assume v == 0;
        p.set();
        //@ check v == 1; // ERROR - p may have another enclosing instance
    }
    public void plainNew() {
        Plain p = new Plain();
        //@ assume v == 0;
        p.set();
        //@ check v == 1; // OK
        //@ check false; // ERROR
    }

    // Same outer class, but with another enclosing instance
    public class Same extends Inner {
        //@ requires s != TestJava.this;
        Same(TestJava s) {
            s.super();
            s.v = 0;
            v = 0;
            setq();
            //@ check s.v == 1; // OK
            //@ check v == 0; // OK
            //@ check false; // ERROR
        }
    }
}

class Other extends TestJava {
    class Sub extends TestJava.Inner {
        //@ assignable \nothing;
        Sub(TestJava s) { s.super(); }

        public void set() { v = 1; } // ERROR - Other.this.v, not s.v
    }
    class Null extends TestJava.Inner {
        Null(/*@ nullable */ TestJava s) { s.super(); } // ERROR
    }
    class Implicit extends TestJava.Inner {
        Implicit(TestJava s) { s.super(); }
        Implicit() {
            super();
            v = 0;
            setq();
            //@ check v == 1; // OK
            //@ check false; // ERROR
        }
    }

    // requires s != this: the inherited specifications say nothing about this.v
    //@ requires s != this;
    public void wrong(TestJava s) {
        Sub i = new Sub(s);
        i.set();
        //@ check v == 1; // ERROR
    }
    //@ requires s != this;
    public void wrongQualified(TestJava s) {
        Sub i = new Sub(s);
        i.setq();
        //@ check v == 1; // ERROR
    }
    //@ requires s != this;
    public void change(TestJava s) {
        Sub i = new Sub(s);
        int o = s.v;
        i.set();
        //@ check s.v == o; // ERROR
    }
    public void pre(Sub i) {
        //@ assume v == 5;
        i.needs5(); // ERROR
    }
}
