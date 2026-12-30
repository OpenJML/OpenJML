// A ghost initialized from a model field with no representation cannot have a value, so the program ends there
// (#1195, #1098), here in the static initializer of A. With --rac-missing-model-rep=zero the ghosts are 0.
class B { // translated before A
    static void m() {
        //@ check A.sg == 0;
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

    //@ ensures h == 1;
    void p() {}

    public static void main(String... args) {
        A a = new A();
        //@ check a.h == 1;
        //@ ghost int k = a.m;
        //@ check k == 0;
        //@ check a.ok == 5;
        //@ check a.ok == 6; // reported
        a.p();
        B.m();
        System.out.println("END");
    }
}
