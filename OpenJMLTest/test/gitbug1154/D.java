// A static invariant that calls a method guards the axioms of a pure method with several spec cases;
// translating the guard must not leave its well-definedness checks in the axioms (#1154)
public class D {
    public final int s;
    public static final D ZERO = new D(0);
    //@ public static invariant ZERO != null && ZERO.s == 0 && ZERO.gs() == 0;

    //@ ensures this.s == s;
    //@ pure
    public D(int s) { this.s = s; }

    //@ requires s >= 0;
    //@ ensures \result == this.s;
    //@ pure
    public int gs() { return s; }

    //@ requires k == 0;
    //@ ensures \result == s;
    //@ also
    //@ requires k != 0;
    //@ ensures \result == 0;
    //@ pure
    public int get(int k) { return k == 0 ? s : 0; }

    public void use(D d) {
        //@ assert d.get(1) == 0;
        //@ assert d.get(0) == d.s;
    }
}
