// A call of an inner-class method havocs a field of the enclosing class on the callee's enclosing instance (#1376)
public class TestJava extends Base {
    public int v;
    public int[] a = new int[5];
    //@ model public int g;
    public int w; //@ in g;
    public int[] m = new int[5]; //@ maps m[*] \into g;

    public class Inner {
        //@ assignable v;
        public void set() { v = 1; }

        //@ assignable v;
        //@ ensures v == 1;
        public void set1() { v = 1; }

        //@ assignable TestJava.this.v;
        public void setq() { v = 1; }

        //@ assignable TestJava.this.v;
        //@ ensures TestJava.this.v == 1;
        public void setq1() { v = 1; }

        //@ assignable a[*];
        public void elems() { }

        //@ assignable g;
        public void group() { w = 1; }

        //@ assignable b;
        public void inherited() { b = 1; }

        public class Two {
            //@ assignable v;
            //@ ensures v == 2;
            public void two() { v = 2; }
        }

        public void insideOK() {
            int o = v;
            set();
            //@ check v == o; // ERROR
        }
        public void newInside() {
            Inner x = new Inner();
            x.set1();
            //@ check v == 1; // OK
            //@ check false; // ERROR
        }
    }
    public void param(Inner i) {
        int o = v;
        i.set();
        //@ check v == o; // ERROR
    }
    public void created() {
        Inner i = new Inner();
        int o = v;
        i.set();
        //@ check v == o; // ERROR
    }
    public void createdPost() {
        Inner i = new Inner();
        //@ assume v == 0;
        i.set1();
        //@ check v == 1; // OK
        //@ check false; // ERROR
    }
    public void qualified(Inner i) {
        int o = v;
        i.setq();
        //@ check v == o; // ERROR
    }
    public void qualifiedPost(Inner i) {
        //@ assume v == 0;
        i.setq1();
        //@ check false; // ERROR
    }
    public static void otherChanged(TestJava p, TestJava q) {
        //@ assume p != q;
        Inner i = p.new Inner();
        int op = p.v;
        int oq = q.v;
        i.set();
        //@ check q.v == oq; // OK
        //@ check p.v == op; // ERROR
    }
    //@ requires a.length > 0;
    public void elements(Inner i) {
        int o = a[0];
        i.elems();
        //@ check a[0] == o; // ERROR
    }
    public void inGroup(Inner i) {
        int o = w;
        int ov = v;
        i.group();
        //@ check v == ov; // OK
        //@ check w == o; // ERROR
    }
    //@ requires m.length > 0;
    public void mapped(Inner i) {
        int o = m[0];
        i.group();
        //@ check m[0] == o; // ERROR
    }
    public void inherited(Inner i) {
        int o = b;
        i.inherited();
        //@ check b == o; // ERROR
    }
    public void nested() {
        Inner.Two t = new Inner().new Two();
        //@ assume v == 0;
        t.two();
        //@ check v == 2; // OK
        //@ check false; // ERROR
    }
    public void local() {
        class L {
            //@ public normal_behavior
            //@   assignable v;
            //@   ensures v == 1;
            public void set() { v = 1; } // OK
        }
        L x = new L();
        //@ assume v == 0;
        x.set();
        //@ check v == 1; // OK
        //@ check false; // ERROR
    }
    public void anonymous() {
        Inner x = new Inner() {
            public void set1() { v = 1; } // OK
        };
        //@ assume v == 0;
        x.set1();
        //@ check v == 1; // OK
        //@ check false; // ERROR
    }
    //@ assignable \nothing;
    public void frame(Inner i) {
        i.set(); // ERROR
    }
}

class Base {
    public int b;
}
