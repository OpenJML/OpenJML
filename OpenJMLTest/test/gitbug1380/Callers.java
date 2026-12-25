// #1380: the signals_only \nothing default of a method usable in specs also holds where it is called from Java
// code, and it constrains the method's own callees, whose RuntimeExceptions need not be declared.
interface I1380 {
    //@ pure
    int f();          // unspecified, usable in specs: signals_only \nothing
}

class Good1380 implements I1380 {
    public int f() { return 1; }
}

class Bad1380 implements I1380 {
    public int f() { throw new IllegalStateException(); }   // reported: the inherited default forbids it
}

class Base1380 {
    //@ ensures \result >= 0;
    //@ spec_pure
    public int g() { return 0; }
}

class SubBad1380 extends Base1380 {
    public int g() { int[] a = new int[0]; return a[0]; }   // reported
}

public class Callers {
    public int n;

    //@ ensures \result == n;
    //@ spec_pure
    public int light() { return n; }

    //@ spec_pure
    public int noSpec() { return n; }

    //@ ensures \result == n;
    public int notPure() { return n; }   // JML default: may throw a RuntimeException

    //@ ensures \result == n;
    //@ signals_only IllegalStateException;
    //@ spec_pure
    public int thrower() { if (n < 0) throw new IllegalStateException(); return n; }

    // A callee with the \nothing default does not throw
    public void callLight() {
        try { light(); } catch (RuntimeException e) { //@ unreachable;
        }
    }

    public void callNoSpec() {
        try { noSpec(); } catch (RuntimeException e) { //@ unreachable;
        }
    }

    public void callInterface(I1380 i) {
        try { i.f(); } catch (RuntimeException e) { //@ unreachable;
        }
    }

    public void callBase(Base1380 b) {
        try { b.g(); } catch (RuntimeException e) { //@ unreachable;
        }
    }

    public void callLibrary(int c) {
        try { Character.isLetter(c); } catch (RuntimeException e) { //@ unreachable;
        }
    }

    public void callNotPure() {
        try { notPure(); } catch (RuntimeException e) { //@ unreachable;   // reported
        }
    }

    // A method with the \nothing default may call only callees that do not throw there
    //@ ensures \result == n;
    //@ spec_pure
    public int callsLight() { return light(); }

    //@ spec_pure
    public int callsNoSpec() { return noSpec(); }

    //@ ensures \result == n;
    //@ spec_pure
    public int callsThrower() { return thrower(); }   // reported: IllegalStateException is not declared

    //@ spec_pure
    public int callsLibrary(String s) { return s.charAt(0); }   // reported: charAt may throw

    //@ requires s.length() > 0;
    //@ spec_pure
    public int callsLibraryOK(String s) { return s.charAt(0); }
}
