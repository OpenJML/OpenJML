public class B {
  public void z() {
    //@ assert false; // Not reported, since B.java is not listed (#1518)
  }

  //@ requires false; // B.java
  public void b() { }
}
