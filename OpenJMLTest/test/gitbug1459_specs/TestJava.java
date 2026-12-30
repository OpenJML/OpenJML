// The specifications of a method are still checked after a class with initializers in its body (#1459)
public class TestJava {
    //@ public normal_behavior
    //@   ensures \result == 1; // violated by wrong_normal(2)
    public static int wrong_normal(int i) {
        Object o = new Object() { int z = 7; };
        return i;
    }

    //@ public behavior
    //@   signals (IllegalStateException e) false; // violated
    //@   signals_only IllegalStateException;
    public static void wrong_exceptional() {
        class L { int z = 7; { z++; } }
        L l = new L();
        throw new IllegalStateException("body");
    }

    //@ public behavior
    //@   signals_only IllegalStateException;
    public static void initializerThrows() {
        Object o = new Object() { int z; { if (true) throw new IllegalStateException("initializer"); } };
    }

    public static void main(String... args) {
        wrong_normal(1);
        System.out.println("no violation so far");
        wrong_normal(2);
        try {
            wrong_exceptional();
        } catch (IllegalStateException e) {
            System.out.println("caught " + e.getMessage());
        }
        try {
            initializerThrows();
        } catch (IllegalStateException e) {
            System.out.println("caught " + e.getMessage());
        }
        System.out.println("END");
    }
}
