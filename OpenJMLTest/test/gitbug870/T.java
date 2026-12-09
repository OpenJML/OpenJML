// Proved by the current z3. z3-4.10.2 (with SMTLIB2_COMPLIANT=true) answers 'unknown' on this proof, with an
// internal error as the reason, yet offers a model; that model is no counterexample (#870)
public class T {
    //@ requires a != 0;
    //@ pure model public static void mul(\bigint a, \bigint b) {
    //@   var c = a * b;
    //@   var d = c / a;
    //@   show a, b, c, d;
    //@   check d == b;
    //@ }
}
