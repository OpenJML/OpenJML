// Callee in a separate file: its clauses are traced with C.java locations (#505)
public class C {
    //@ requires x > 0;
    //@ ensures \result == x;
    //@ pure
    public static int pos(int x) { return x; }

    //@ pure
    public static int nospec(int x) { return x; }
}
