public class AZC extends z.C {

  //@ assignable \nothing; signals_only RuntimeException; // m() may throw (#1380)
  //@ pure
  public void mm() {
    m();
  }
}
