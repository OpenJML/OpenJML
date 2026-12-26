// The fix for #1385 leaves the unfolding of a recursive pure method's definition alone
public class Rec {
    //@ public normal_behavior
    //@   requires 0 <= n;
    //@   ensures \result == (n == 0 ? 0 : n + sum(n-1));
    //@   measured_by n;
    //@ spec_pure
    //@ model public static \bigint sum(\bigint n);

    //@ requires n >= 3;
    public static void symbolicSteps(int n) {
        //@ assert sum(n) == n + (n-1) + (n-2) + sum(n-3);
    }

    public static void literal() {
        //@ assert sum(3) == 6;
    }

    // The recursive definition as a quantified fact over one variable
    //@ public normal_behavior
    //@   requires 0 <= n;
    //@   ensures \result == sum(n);
    //@   ensures \forall \bigint i; 1 <= i; sumq(i) == i + sumq(i-1);
    //@ spec_pure
    //@ model public static \bigint sumq(\bigint n);

    //@ ensures \forall \bigint i; 1 <= i; sum(i) == i + sum(i-1);
    //@ ensures \forall \bigint i; 1 <= i; sumq(i) == i + sum(i-1);
    public static void lemma() {}

    public static void wrong() {
        //@ assert sum(2) == 4; // ERROR
    }
}
