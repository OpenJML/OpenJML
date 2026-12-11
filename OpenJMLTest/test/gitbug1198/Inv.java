// Invariants of a parameter, for a type established by a cast or a pattern match (#1198)
public class Inv {
    public int a; //@ public invariant a >= 0;

    //@ pure
    public int get() { return a; }

    public boolean sameCast(/*@ nullable */ Object o) {
        if (!(o instanceof Inv)) return false;
        Inv that = (Inv) o;
        return get() == that.get(); // verifies
    }

    public boolean samePattern(/*@ nullable */ Object o) {
        if (!(o instanceof Inv that)) return false;
        return get() == that.get(); // verifies
    }

    public boolean sameTyped(Inv that) {
        return get() == that.get(); // verifies
    }

    public int viaSwitch(/*@ nullable */ Object o) {
        return switch (o) {
            case Inv i -> get() == i.get() ? 1 : 0; // verifies
            case null, default -> 0;
        };
    }

    //@ requires o instanceof Inv;
    public void broken(Object o) {
        Inv that = (Inv) o;
        that.a = -1;
        that.get(); // fails: the invariant no longer holds
    }

    //@ requires o instanceof Inv;
    //@ ensures \result >= 0;
    public int entryValue(Object o) {
        Inv that = (Inv) o;
        return that.a; // verifies
    }

    //@ requires o instanceof Inv;
    //@ ensures \result >= 1;
    public int tooStrong(Object o) {
        return ((Inv) o).a; // fails: only a >= 0 is known
    }

    //@ requires o instanceof Inv;
    //@ ensures \result >= 0;
    public int reassigned(Object o) {
        o = new Inv();
        return ((Inv) o).a; // verifies: a new Inv satisfies its invariant after its constructor
    }
}

class Sub extends Inv {
    public int b; //@ public invariant b > 0;

    public Sub() { b = 1; }

    //@ requires o instanceof Sub;
    //@ ensures \result > 0;
    public int subField(Inv o) {
        return ((Sub) o).b; // verifies
    }

    //@ ensures \result > 0;
    public int noCast(Inv o) {
        return o instanceof Sub s ? s.b : 1; // verifies
    }
}
