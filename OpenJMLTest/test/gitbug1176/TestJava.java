// Uses keywords from extension classes once missing from the fallback list of extension classes (#1176)
public class TestJava {
  //@ recommends i > 0 else IllegalArgumentException;
  //@ ensures \result <==> (i > 0);
  //@ ensures \result ==> i != 0;
  public boolean m(int i) {
    if (i <= 0) throw new IllegalArgumentException();
    return true;
  }
}
