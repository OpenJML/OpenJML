public class TestJava {

  static public class C {
    public int c;
    public int d;
    //@ public normal_behavior
    //@   assignable this.*;
    public void next() { c = 1; }
  }
  public int x;

  //@ assignable t.*;
  public void call(/*@ non_null */ C t) {
    t.next();
  }

  //@ requires s != t;
  //@ assignable s.*;
  public void callOther(/*@ non_null */ C t, /*@ non_null */ C s) {
    t.next(); // ERROR
  }

  //@ assignable t.c;
  public void callPart(/*@ non_null */ C t) {
    t.next(); // ERROR
  }

  //@ assignable t.*;
  public void havoc(/*@ non_null */ C t) {
    //@ havoc t.*;
  }

  //@ assignable t.c;
  public void havocPart(/*@ non_null */ C t) {
    //@ havoc t.*; // ERROR
  }

  //@ assignable t.*;
  public void loop(/*@ non_null */ C t) {
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies t.*;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) { t.next(); }
  }

  //@ assignable t.c, t.d;
  public void loopPart(/*@ non_null */ C t) {
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies t.c;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) { t.next(); } // ERROR
  }

  // t.* does not include the fields of the class that encloses C
  public void enclosing(/*@ non_null */ C t) {
    x = 0;
    //@ havoc t.*;
    //@ check x == 0;
  }
}
