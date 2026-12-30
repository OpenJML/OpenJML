// #1098: a model field without a representation that is read indirectly: by an old clause, a model method, a local variable
// of a model method, or the represents clause of another model field
interface I {
    //@ model public instance int v; in c;
    //@ model public pure default int mv() { return v + 1; }
    //@ model public pure default int ml() { int k = v; return k; }
    //@ model public instance int c;
    //@ represents c = v;
}

class Good implements I {
    //@ public represents v = 7;
}

class Bad implements I {
}

public class A {
    //@ public normal_behavior
    //@   old int x = i.v;
    //@   ensures x == 1;
    public static void old(I i) { }

    // Each check is false for Good, skipped for Bad
    static void test(I i) {
        old(i);
        //@ check i.mv() == 0;
        //@ check i.ml() == 0;
        //@ check i.c == 0;
    }

    public static void main(String... args) {
        System.out.println("Good");
        test(new Good());
        System.out.println("Bad");
        test(new Bad());
        System.out.println("END");
    }
}
