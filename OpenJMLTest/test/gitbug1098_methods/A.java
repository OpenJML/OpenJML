// #1098: a model method without a body is treated like a model field without a representation: whether a clause that uses
// it is checked depends on the object
interface I {
    //@ model public pure default int value();
}

class Good implements I {
    //@ model public pure int value() { return 1; }
}

class Bad implements I {
}

public class A {
    //@ model public pure int own();
    public int n = 0;

    static void test(I i) {
        //@ check i.value() == 2; // false for Good, skipped for Bad
    }

    //@ ensures own() == 1;
    //@ ensures n == 1; // false
    void post() { }

    //@ requires own() == 1;
    //@ ensures n == 2; // not checked, since the precondition is not known
    void pre() { }

    public static void main(String... args) {
        System.out.println("Good");
        test(new Good());
        System.out.println("Bad");
        test(new Bad());
        A a = new A();
        a.post();
        a.pre();
        //@ ghost int g = a.own(); // cannot be skipped: ends the program
        System.out.println("END");
    }
}
