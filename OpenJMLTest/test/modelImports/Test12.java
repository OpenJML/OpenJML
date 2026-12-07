//@ model import static p.S.sm;
//@ model import static p.S.sx;

public class Test12 {
  //@ ensures \result == sm() + sx;
  public int m() {
    return p.S.sm() + p.S.sx;
  }
  //@ ensures \result == sm() + sx + 1; // ERROR - not established
  public int k() {
    return p.S.sm() + p.S.sx;
  }
}
