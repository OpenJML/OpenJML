public class ACn extends C {

  //@ pure
  public void mm() {
    m(); // ERROR: mm is pure, so signals_only \nothing by default, and m() may throw (#1380)
  }
}
