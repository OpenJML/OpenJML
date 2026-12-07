// An Error is not constrained by JML and propagates unchanged; under RAC it is not replaced by a
// ClassCastException (#1191)
public class A {
  static void m() { throw new Error("boom"); }

  // signals_only does not constrain Errors
  //@ signals_only IllegalArgumentException;
  static void n() { throw new Error("bang"); }

  // An Error from a callee passes through the caller
  static void p() { m(); }

  public int f;
  //@ public invariant f >= 0;

  // The invariant is not checked when an Error escapes
  public void q() { f = -1; throw new Error("inv"); }

  public static void main(String... args) {
    try { m(); } catch (Throwable t) { System.out.println(t); }
    try { n(); } catch (Throwable t) { System.out.println(t); }
    try { p(); } catch (Throwable t) { System.out.println(t); }
    try { new A().q(); } catch (Throwable t) { System.out.println(t); }
  }
}
