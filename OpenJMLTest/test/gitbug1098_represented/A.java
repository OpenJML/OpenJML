// #1098: model fields of an interface and an abstract class that every concrete class represents are not reported,
// so this compiles with --rac-missing-model-field-rep=fail
interface I {
    //@ public model instance int size;

    //@ ensures \result == size;
    int size();
}

abstract class Abs implements I {
    //@ public model int extra;

    //@ ensures \result == extra;
    abstract int extra();
}

// Never implemented
interface Unused {
    //@ public model instance int unused;
}

public class A extends Abs {
    int n = 3; //@ in size, extra;
    //@ represents size = n;
    //@ represents extra = n + 1;

    public int size() { return n; }
    int extra() { return n + 2; } // false postcondition

    public static void main(String... args) {
        A a = new A();
        System.out.println(a.size());
        System.out.println(a.extra());
        System.out.println("END");
    }
}
