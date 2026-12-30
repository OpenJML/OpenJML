// #1098: an instance model field declared in an interface or abstract class is reported as having no representation
// only for a concrete class that inherits it without a represents clause, not where the field is declared.
interface I {
    //@ public model instance int size;

    //@ ensures \result == size;
    int size();
}

abstract class Abs implements I {
    //@ public model int extra;
    //@ private model int hidden; // reported here: no other class can represent it
    //@ public model static int count; // reported here: a static field is not inherited by instances

    //@ ensures \result == extra;
    abstract int extra();
}

// Never implemented, so its field is not reported
interface Unused {
    //@ public model instance int unused;
}

// Represents both fields
class Good extends Abs {
    int n = 3; //@ in size, extra;
    //@ represents size = n;
    //@ represents extra = n + 1;

    public int size() { return n; }
    int extra() { return n + 2; } // false postcondition
}

// Inherits both representations
class Sub extends Good {
}

// An abstract class with a representation of the interface's field
abstract class Partial extends Abs {
    int k = 5; //@ in size;
    //@ represents size = k;
    public int size() { return k; }
}

// Lacks a representation of extra only
class Bad1 extends Partial {
    int extra() { return 0; }
}

// Lacks representations of both; one report names them
class Bad2 extends Abs {
    public int size() { return 0; }
    int extra() { return 0; }
}

public class A {
    static void call(I i) { System.out.println(i.size()); }
    static void call(Runnable r) { r.run(); }

    public static void main(String... args) {
        Good g = new Sub();
        System.out.println(g.size());
        System.out.println(g.extra());
        // An anonymous class with no representation
        I j = new I() {
            public int size() { return 8; }
        };
        System.out.println(j.size());
        // Function objects cannot have a represents clause
        I f = () -> 9;
        System.out.println(f.size());
        I h = g::size;
        System.out.println(h.size());
        // Overloads: the lambda is attributed more than once but reported once
        call(() -> 10);
        System.out.println("END");
    }
}
