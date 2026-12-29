public class TestJava {
  public final int f; public int x;
  //@ public normal_behavior
  //@   ensures f == 7;
  public TestJava(int i) {
    this.f = 7;
    //@ maintaining 0 <= k <= 2;
    //@ loop_modifies this.*;
    //@ decreases 2 - k;
    for (int k = 0; k < 2; k++) { x = k; }
  }
  //@ public normal_behavior
  //@   ensures f == 7;
  public TestJava(boolean b) {
    this.f = 7;
    //@ havoc this.*;
  }
  //@ public normal_behavior
  //@   ensures f == 5; // ERROR default
  public TestJava(char c) {
    //@ refining
    //@   ensures true;
    { this.f = 7; }
  }
  //@ public normal_behavior
  //@   ensures f == 5; // ERROR everything
  public TestJava(short c) {
    //@ refining
    //@   assignable \everything;
    //@   ensures true;
    { this.f = 7; }
  }
  //@ public normal_behavior
  //@   ensures f == 5; // ERROR default, unqualified
  public TestJava(long c) {
    //@ refining
    //@   ensures true;
    { f = 7; }
  }
}
