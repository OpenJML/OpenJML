// getf is pure, not spec_pure: a recursive call to it in its own spec is cut off and keeps only its
// non-null fact (#1281), so m's postcondition is not provable; this once overflowed the stack (#1270).
// RS.java is the same with getf spec_pure, which verifies.
public class R {
  public R next_;
  //@ requires 0 <= n;
  //@ ensures \result == (n == 0 ? this : (getf(n-1) == null ? null : getf(n-1).next_));
  //@ measured_by n; signals_only \nothing;
  /*@ pure */ public R getf(int n) { return n == 0 ? this : (getf(n-1) == null ? null : getf(n-1).next_); }

  //@ ensures \result == getf(1);
  /*@ pure */ public R m() { return next_; }
}
