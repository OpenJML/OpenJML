public class B {
  public void zz() {
    //@ assert false; // Not reported, since B.java is not listed (#1518)
  }

  //@ requires false; // srcx/B.java
  public void b() { }
}
