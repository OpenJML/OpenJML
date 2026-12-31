// Methods of the anonymous classes in the static initialization of an enum are verified (#1322).
// Each 'assert false', and the postcondition of B.f, must be reported.
public enum E {
    A { int f(int i) { //@ assert false;
            return 1; } },
    B { int f(int i) { return -i; } },      // violates the inherited postcondition
    C { int f(int i) { return i; }          // OK
        class In { void m() { //@ assert false;
        } }
      },
    D(new F() { public void g() { //@ assert false;
      } });

    interface F { void g(); }

    static F field = new F() { public void g() { //@ assert false;
    } };
    static { F local = new F() { public void g() { //@ assert false;
    } }; }

    E() {}
    E(F f) {}

    //@ requires i >= 0;
    //@ ensures \result >= 0;
    int f(int i) { return 0; }
}
