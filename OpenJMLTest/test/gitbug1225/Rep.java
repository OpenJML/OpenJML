// A JML function such as \java_math in a branch of a conditional, where a type is expected, attributes (#1225)
public class Rep {
    //@ public model int hc; in equalityState;
    // Object's theHashCode is a model method: an override of hashCode defines it (#1255)
    //@ also public normal_behavior
    //@   reads this.equalityState;
    //@   ensures \result == hc;
    //@ public model pure int theHashCode();
    private boolean p; //@ in hc;
    private int v; //@ in hc;
    //@ private invariant 0 <= v < 1000;
    //@ private represents hc = p ? \java_math(v + 1) : 0;

    //@ also public normal_behavior
    //@   ensures \result == hc;
    //@ pure
    @Override
    public int hashCode() {
        return p ? v + 1 : 0;
    }

    //@ public normal_behavior
    //@   ensures \result == hc;
    //@ pure
    public int hashCodeBad() {
        return p ? v + 2 : 0; // ERROR - differs from the represents when p
    }
}
