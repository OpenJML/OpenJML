public class AC extends C {

  //@ signals_only RuntimeException; pure // m() may throw (#1380)
  public void mm() {
    m();
  }
}
