// Star static model import: visible in JML only
//@ model import static p.S.*;

public class Test9 {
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
