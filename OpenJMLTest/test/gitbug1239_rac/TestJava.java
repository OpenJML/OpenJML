// RAC of the superclass constructor's specification at the creation of an anonymous object (#1239)
public class TestJava {
    static class A {
        public int k;
        //@ requires x > 0;
        //@ ensures k == x;
        //@ signals_only \nothing;
        public A(int x) { k = x; }
    }
    public static void main(String... args) {
        System.out.println(new A(5) { }.k);
        System.out.println(new A(5) { int z = 7; }.k);
        System.out.println(new A(5) { { k = 9; } }.k); // no report: the initializer changes k after A's constructor
        try {
            new A(5) { { if (true) throw new IllegalStateException("initializer"); } }; // no report, similarly
        } catch (IllegalStateException e) {
            System.out.println("caught " + e.getMessage());
        }
        System.out.println(new A(0) { }.k); // precondition violated
        System.out.println(new A(0) { { k = 9; } }.k); // precondition violated
    }
}
