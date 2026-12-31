public class A extends B {

  public void m() {
    //@ assert false;
  }

  public void callsB() {
    b(); // The report shows which B.java is used
  }
}
