// Named static model imports: visible in JML only
//@ model import static p.S.sx;
//@ model import static p.S.sm;
//@ model import static p.S.N;

public class Test8 {
  //@ ghost int g = sx + sm(); // OK
  //@ ghost N n; // OK
  //@ ensures \result == sx + sm(); // OK
  public int m() {
    return sx + sm(); // ERROR x2
  }
  public void k() {
    N n = null; // ERROR
  }
}
