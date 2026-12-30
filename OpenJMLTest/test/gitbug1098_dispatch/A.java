// #1098: whether a clause that reads a model field through an interface is checked or skipped depends on the object
interface I {
    //@ public model instance int size;

    //@ ensures \result == size;
    int size();
}

class Good implements I {
    int n = 3; //@ in size;
    //@ represents size = n;
    public int size() { return n + 1; } // false postcondition
}

class Bad implements I {
    public int size() { return 5; }
}

public class A {
    static void test(I i) {
        //@ check i.size == 4; // false for Good, skipped for Bad
        System.out.println(i.size());
    }

    public static void main(String... args) {
        test(new Good());
        test(new Bad());
        System.out.println("END");
    }
}
