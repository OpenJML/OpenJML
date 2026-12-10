// A ghost initialized from a model field with no representation is left uninitialized,
// and JML that uses it is skipped, as for any untranslatable ghost initializer (#1195)
class B { // translated before A
    static void m() {
        //@ check A.sg == 0; // skipped
    }
}

public class A {
    //@ model public int m;          // no represents clause
    //@ static model public int sm;  // no represents clause
    //@ model public int r;
    //@ represents r = 5;
    //@ ghost public int g = m;
    //@ ghost public int h = m + 1;
    //@ static ghost public int sg = sm;
    //@ ghost public int ok = r;

    //@ ensures h == 1; // skipped
    void p() {}

    public static void main(String... args) {
        A a = new A();
        //@ check a.h == 1; // skipped
        //@ ghost int k = a.m;
        //@ check k == 0; // skipped
        //@ check a.ok == 5;
        //@ check a.ok == 6; // reported
        a.p();
        B.m();
        System.out.println("END");
    }
}
