// JML functions in a conditional branch get ordinary type errors, not a crash (#1225)
public class Lossy {
    public void m(boolean p, long v, int[] a) {
        //@ ghost int g = p ? \java_math(v) : 0; // ERROR - a long conditional: lossy conversion
        //@ ghost boolean f = p ? \fresh(a) : false; // ERROR - \fresh not allowed in a declaration
    }
}
