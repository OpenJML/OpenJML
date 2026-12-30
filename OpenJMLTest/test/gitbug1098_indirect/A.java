// #1098: a model field without a representation that is read in an old clause, a model method or a represents clause:
// the clauses that use it, also indirectly, are skipped. The other clauses are checked.
public class A {
    //@ public model int count; //@ in derived;
    public int n = 1;

    //@ old int c = count;
    //@ ensures c == 0;
    //@ ensures n == 2; // not checked, since the old clause has no value
    public void old_() { }

    //@ model public pure int twice() { return 2*count; }

    //@ ensures twice() == 0;
    //@ ensures n == 3; // false
    public void modelMethod() { }

    //@ public model int derived;
    //@ public represents derived = 2*count;

    //@ ensures derived == 0;
    //@ ensures n == 4; // false
    public void represents_() { }

    //@ requires count == 0;
    //@ ensures n == 5; // not checked, since the precondition is not known
    public void requires_() { }

    //@ public model static int scount;

    //@ ensures scount == 0;
    //@ ensures n == 6; // false
    public void static_() { }

    //@ ensures scount == 0;
    //@ ensures k > 0; // false
    public static void staticMethod(int k) { }

    static int m = 7; //@ in srep;
    //@ public model static int srep;
    //@ static represents srep = m;

    //@ ensures srep == 8; // false
    public static void staticRepresented() { }

    public static void main(String... args) {
        A a = new A();
        a.old_();
        a.modelMethod();
        a.represents_();
        a.requires_();
        a.static_();
        staticMethod(0);
        staticRepresented();
        System.out.println("END");
    }
}
