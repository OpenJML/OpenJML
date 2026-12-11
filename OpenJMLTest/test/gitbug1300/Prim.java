// Calls that cannot see a final field being initialized keep their frames and function encoding (#1300)
public class Prim {
    final int f;
    static final int SF;

    //@ normal_behavior
    //@   reads \nothing;
    //@ pure helper
    int get() { return f; }

    static {
        int a = Fun.id(1);
        SF = a;
        //@ assert Fun.id(1) == a; // OK - id takes only primitives and is declared in another class
    }

    Prim() {
        int a = Fun.id(2);
        f = a;
        //@ assert Fun.id(2) == a; // OK - id takes only primitives
    }

    Prim(Object o, Prim p) {
        f = 0;
        int a = p.get();
        boolean b = o.equals(o);
        //@ assert p.get() == a; // OK - equals writes only privateState, a final model datagroup
    }
}

class Fun {
    //@ normal_behavior
    //@   reads \nothing;
    //@ no_state
    static int id(int a) { return a; }
}
