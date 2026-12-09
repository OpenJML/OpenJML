public class R {
  public R next_;
  //@ requires 0 <= n;
  //@ ensures \result == (n == 0 ? this : (getf(n-1) == null ? null : getf(n-1).next_));
  //@ measured_by n;
  /*@ pure */ public R getf(int n) { return n == 0 ? this : (getf(n-1) == null ? null : getf(n-1).next_); }

  //@ ensures \result == getf(1);
  /*@ pure */ public R m() { return next_; }
}
