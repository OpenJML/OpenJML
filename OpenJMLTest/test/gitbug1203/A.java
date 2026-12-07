// A ghost field whose initializer RAC cannot translate once crashed code generation;
// JML that reads or sets such a field is skipped (#1203)
class B { // translated before A
    static void m() {
        //@ check A.sb; // skipped
        //@ check A.ok == 6; // reported
    }
}

public class A {
    //@ static ghost boolean sb = (\forall int i; ; i >= 0);
    //@ public ghost boolean ib = (\forall int i; ; i >= 0);
    //@ static ghost long sd = \duration(true);
    //@ ghost long id = \duration(true);
    //@ static ghost int ok = 5;
    //@ public ghost long[] arr = { \duration(true) }; // non-null: its implicit checks are skipped too
    //@ static ghost Object sarr = new long[]{ \duration(true) };

    //@ ensures ib; // skipped
    public A() {}

    public static void main(String[] args) {
        A a = new A();
        //@ check sb; // skipped
        //@ check a.ib; // skipped
        //@ check sd == 1; // skipped
        //@ check later; // skipped: declared below
        //@ set sb = true; // skipped
        //@ check ok == 5;
        //@ check ok == 6; // reported
        B.m();
        new C().m();
        System.out.println("END");
    }

    //@ static ghost boolean later = (\forall int i; ; i >= 0);
}

class C extends A {
    //@ ensures ib; // skipped: inherited
    void m() {
        //@ check this.id == 1; // skipped
    }
}
