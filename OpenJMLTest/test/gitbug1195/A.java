// A ghost initialized from a model field with no representation is left uninitialized,
// and JML that uses it is skipped, as for any untranslatable ghost initializer (#1195)
public class A {
    //@ model public int m;          // no represents clause
    //@ model public int r;
    //@ represents r = 5;
    //@ ghost public int g = m;
    //@ ghost public int h = m + 1;
    //@ ghost public int ok = r;

    public static void main(String... args) {
        A a = new A();
        //@ check a.h == 1; // skipped
        //@ ghost int k = a.m;
        //@ check k == 0; // skipped
        //@ check a.ok == 5;
        //@ check a.ok == 6; // reported
        System.out.println("END");
    }
}
