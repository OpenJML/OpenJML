// #1098: with --rac-missing-model-rep=zero, a member that is non-null has no zero-equivalent value,
// so it is treated as with 'fail'; each check marked 'false' is evaluated and reported
interface I {
    //@ model public instance int i;
    //@ model public instance String d;
    //@ model public instance non_null String s;
    //@ model public instance nullable String n;
    //@ model public instance int[] a;
    //@ model public instance int nullable [] b;
    //@ model public instance \bigint big;
    //@ model public instance \seq<Integer> q;
    //@ model public spec_pure default int mi();
    //@ model public spec_pure default String md();
    //@ model public spec_pure default non_null String ms();
    //@ model public spec_pure default nullable String mn();
    //@ model public spec_pure default int[] ma();
    //@ model public spec_pure default int nullable [] mb();
}

/*@ nullable_by_default */ interface N {
    //@ model public instance String d;
    //@ model public instance non_null String s;
    //@ model public spec_pure default String md();
    //@ model public spec_pure default non_null String ms();
}

class Bad implements I { }

class BadN implements N { }

public class A {
    static void test(I i) {
        //@ check i.i != 0;    // false
        //@ check i.d != null; // no value
        //@ check i.s != null; // no value
        //@ check i.n != null; // false
        //@ check i.a != null; // no value
        //@ check i.b != null; // false
        //@ check i.big != 0;  // false
        //@ check i.q.length != 0; // false
        //@ check i.mi() != 0;    // false
        //@ check i.md() != null; // no value
        //@ check i.ms() != null; // no value
        //@ check i.mn() != null; // false
        //@ check i.ma() != null; // no value
        //@ check i.mb() != null; // false
    }

    static void testN(N i) {
        //@ check i.d != null; // false
        //@ check i.s != null; // no value
        //@ check i.md() != null; // false
        //@ check i.ms() != null; // no value
    }

    //@ model public String own;
    public void instance() { } // no implicit check that own is not null

    public static void main(String... args) {
        System.out.println("I");
        test(new Bad());
        System.out.println("N");
        testN(new BadN());
        new A().instance();
        //@ ghost nullable String gn = new Bad().n;
        //@ ghost String g = new Bad().s; // no value: ends the program
        System.out.println("END");
    }
}
