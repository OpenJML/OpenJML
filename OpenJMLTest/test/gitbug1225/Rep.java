// A JML function such as \java_math in a branch of a conditional, where a type is expected, attributes (#1225)
public class Rep {
    private boolean p; //@ in theHashCode;
    private int v; //@ in theHashCode;
    //@ private invariant 0 <= v < 1000;
    //@ private represents theHashCode = p ? \java_math(v + 1) : 0;

    //@ also public normal_behavior
    //@   ensures \result == theHashCode;
    //@ pure
    @Override
    public int hashCode() {
        return p ? v + 1 : 0;
    }

    //@ public normal_behavior
    //@   ensures \result == theHashCode;
    //@ pure
    public int hashCodeBad() {
        return p ? v + 2 : 0; // ERROR - differs from the represents when p
    }
}
