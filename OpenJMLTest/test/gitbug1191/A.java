// RAC lets an Error propagate unchanged, rather than replacing it with a ClassCastException (#1191)
public class A {
  static void m() { throw new Error("boom"); }

  // signals_only does not constrain Errors
  //@ signals_only IllegalArgumentException;
  static void n() { throw new Error("bang"); }

  // An Error from a callee passes through the caller
  static void p() { m(); }

  public static void main(String... args) {
    try { m(); } catch (Throwable t) { System.out.println(t); }
    try { n(); } catch (Throwable t) { System.out.println(t); }
    try { p(); } catch (Throwable t) { System.out.println(t); }
  }
}
