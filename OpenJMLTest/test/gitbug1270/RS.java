// As R, but getf is spec_pure, so its recursive uses in specs are function applications and m verifies (#1270)
public class RS {
  public RS next_;
  //@ requires 0 <= n;
  //@ ensures \result == (n == 0 ? this : (getf(n-1) == null ? null : getf(n-1).next_));
  //@ measured_by n;
  /*@ spec_pure */ public RS getf(int n) { return n == 0 ? this : (getf(n-1) == null ? null : getf(n-1).next_); }

  //@ ensures \result == getf(1);
  /*@ pure */ public RS m() { return next_; }
}
