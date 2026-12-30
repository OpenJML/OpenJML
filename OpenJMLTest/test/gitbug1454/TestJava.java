// Specifications of an inner class that name its enclosing instance, inherited by a subclass in another outer class (#1454)
public class TestJava {
    public int v;

    public class Inner {
        //@ ensures v == 1;
        public void set() { v = 1; }
        //@ ensures TestJava.this.v == 2;
        public void setq() { v = 2; }
        //@ requires v >= 0;
        //@ ensures v == \old(v) + 1;
        public void inc() { v = v + 1; }
    }
    // in the same outer class
    public class Same extends Inner {
        public void set() { super.set(); }
        public void setq() { v = 7; } // ERROR
    }
    public void own(Inner i) {
        i.set();
        i.setq();
    }

    public static void main(String... args) {
        TestJava t = new TestJava();
        Other o = new Other();
        System.out.println("Same");
        t.own(t.new Same());
        System.out.println("Sub");
        Inner i = o.new Sub();
        i.set();
        i.setq();
        o.v = -5;
        i.inc(); // ERROR - precondition
        System.out.println("Bad");
        o.v = 0;
        i = o.new Bad();
        i.set(); // ERROR
        i.setq(); // ERROR
        System.out.println("Qualified");
        o.v = 0;
        i = o.new Qualified(t);
        i.set(); // OK - sets t.v, not o.v
        i.setq();
        System.out.println(t.v + " " + o.v);
        System.out.println("Unrelated");
        i = new Unrelated().new Sub(t);
        i.set();
        i.setq();
        System.out.println(t.v);
        System.out.println("END");
    }
}

// The enclosing instance of Inner is that of Sub
class Other extends TestJava {
    class Sub extends TestJava.Inner {
        public void set() { super.set(); }
        public void setq() { super.setq(); }
        public void inc() { super.inc(); }
    }
    class Bad extends TestJava.Inner {
        public void set() { v = 3; } // ERROR
        public void setq() { v = 3; } // ERROR
    }
    // The enclosing instance of Inner is s
    class Qualified extends TestJava.Inner {
        Qualified(TestJava s) { s.super(); }
        public void set() { super.set(); }
        public void setq() { super.setq(); }
    }
}

class Unrelated {
    class Sub extends TestJava.Inner {
        int k;
        //@ ensures k == 1;
        Sub(TestJava s) { s.super(); k = 1; }
        public void set() { super.set(); }
        public void setq() { super.setq(); }
    }
}
