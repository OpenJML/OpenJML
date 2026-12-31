public class B {

  public void n() {
    //@ assert false; // Not reported, since B.java is not listed (#1518)
  }

  //@ requires false; // srcp/B.java
  public void b() { }
}
