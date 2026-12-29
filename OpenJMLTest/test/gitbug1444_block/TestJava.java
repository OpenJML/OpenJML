public class TestJava {

  static public class Node { public int v; public /*@ nullable */ Node next; }
  //@ public model \datagroup g;
  public int x; //@ in g;
  public int y;
  public int z;

  //@ public normal_behavior
  //@   assignable g;
  public void callee() { x = 5; }

  // ---- the statements are checked against the frame of the block

  public void bodyOutside() {
    //@ refining
    //@   assignable x;
    //@   ensures true;
    { x = 1; y = 5; } // ERROR y
  }

  public void bodyCall() {
    //@ refining
    //@   assignable y;
    //@   ensures true;
    { callee(); } // ERROR g
  }

  public void bodyNothing() {
    //@ refining
    //@   assignable \nothing;
    //@   ensures true;
    { int k = 1; k = 2; x = k; } // ERROR x
  }

  public void bodyInGroup() {
    //@ refining
    //@   assignable g;
    //@   ensures x == 5;
    { x = 5; }
    //@ check x == 5;
  }

  public void bodyFresh() {
    //@ refining
    //@   assignable \nothing;
    //@   ensures true;
    { Node n = new Node(); n.v = 5; }
  }

  // The frame is evaluated at the beginning of the block
  //@ requires a.length > 3;
  public void bodyPreState(int /*@ non_null */ [] a) {
    int i = 0;
    //@ refining
    //@   assignable i, a[i];
    //@   ensures true;
    { a[i] = 1; i = 1; a[i] = 2; } // ERROR second a[i]
  }

  public int bodyLocal() {
    int k = 0;
    //@ refining
    //@   assignable x;
    //@   ensures true;
    { k = 1; x = 1; } // ERROR k
    return k;
  }

  public void bodyIntersection() {
    //@ refining
    //@   assignable x, y;
    //@   assignable x, z;
    //@   ensures true;
    { x = 1; y = 1; } // ERROR y
  }

  // ---- the frame of the block is checked against the enclosing frame

  //@ public normal_behavior
  //@   assignable x;
  public void frameOutside() {
    //@ refining
    //@   assignable y; // ERROR
    //@   ensures true;
    { }
  }

  public void frameInLoop() {
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies x;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) {
      //@ refining
      //@   assignable y; // ERROR
      //@   ensures true;
      { }
    }
  }

  public void frameNested() {
    //@ refining
    //@   assignable x;
    //@   ensures true;
    {
      //@ refining
      //@   assignable y; // ERROR
      //@   ensures true;
      { }
    }
  }

  public void loopInBlock() {
    //@ refining
    //@   assignable x;
    //@   ensures true;
    {
      //@ maintaining 0 <= i <= 2;
      //@ loop_modifies y; // ERROR
      //@ decreases 2 - i;
      for (int i = 0; i < 2; i++) { }
    }
  }

  // ---- without an assignable clause, the frame of a block is the enclosing frame

  //@ assignable x;
  //@ requires y == 0;
  public void defaultMethod() {
    x = 0;
    //@ refining
    //@   ensures true;
    { }
    //@ check y == 0;
    //@ check x == 0; // ERROR
  }

  public void defaultEverything() {
    x = 0; y = 0;
    //@ refining
    //@   ensures true;
    { x = 5; }
    //@ check y == 0; // ERROR
  }

  //@ requires b ==> y == 0;
  //@ requires !b ==> x == 0;
  //@ {|
  //@   requires b;
  //@   assignable x;
  //@ also
  //@   requires !b;
  //@   assignable y;
  //@ |}
  public void defaultCases(boolean b) {
    //@ refining
    //@   ensures true;
    { }
    //@ check b ==> y == 0;
    //@ check !b ==> x == 0;
    //@ check b ==> x == \old(x); // ERROR
  }

  public void defaultInLoop() {
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies x;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) {
      x = 0;
      //@ ghost int yy = y;
      //@ refining
      //@   ensures true;
      { }
      //@ check y == yy;
      //@ check x == 0; // ERROR
    }
  }

  public void defaultInBlock() {
    y = 0;
    //@ refining
    //@   assignable x;
    //@   ensures true;
    {
      x = 0;
      //@ refining
      //@   ensures true;
      { }
      //@ check y == 0;
      //@ check x == 0; // ERROR
    }
  }

  // A method's frame does not name local variables; a block may change those that it assigns
  //@ assignable \nothing;
  public void defaultLocal() {
    int k = 0; int j = 0;
    //@ refining
    //@   ensures true;
    { k = 5; int i = 0; i++; }
    //@ check j == 0;
    //@ check k == 0; // ERROR
  }

  // Nor does it name objects allocated in the method
  //@ assignable \nothing;
  public void defaultFresh() {
    Node n = new Node(); n.v = 0;
    //@ refining
    //@   ensures true;
    { n.v = 5; }
    //@ check n.v == 0; // ERROR
  }

  //@ requires y == 0;
  //@ assignable g;
  public void defaultCall() {
    x = 0;
    //@ refining
    //@   ensures true;
    { callee(); }
    //@ check y == 0;
    //@ check x == 0; // ERROR
  }

  //@ requires a.length > 3 && a[1] == 0;
  //@ assignable a[0];
  public void defaultArray(int /*@ non_null */ [] a) {
    a[0] = 0;
    //@ refining
    //@   ensures true;
    { a[0] = 5; }
    //@ check a[1] == 0;
    //@ check a[0] == 0; // ERROR
  }

  // The enclosing frame is evaluated at the beginning of the method
  //@ requires n.next != null && n.next != n && y == 0 && n.v == 0;
  //@ assignable n.next.v;
  public void defaultPreState(/*@ non_null */ Node n) {
    //@ ghost Node n0 = n;
    n = n.next;
    n.v = 0;
    //@ refining
    //@   ensures true;
    { n.v = 5; }
    //@ check y == 0;
    //@ check n0.v == 0;
    //@ check n.v == 0; // ERROR
  }

  public /*@ nullable */ Node link;
  //@ public normal_behavior
  //@   requires link != null;
  //@   assignable link.v;
  public void writeLink() { link.v = 5; }

  // The callee writes link.v for the value of link at the call
  //@ assignable link, n.v;
  public void defaultCallMoved(/*@ non_null */ Node n) {
    n.v = 0; link = null;
    //@ refining
    //@   ensures true;
    { link = n; writeLink(); }
    //@ check n.v == 0; // ERROR
  }

  //@ requires x == 0;
  //@ assignable \nothing;
  public void defaultLocalArray() {
    //@ refining
    //@   ensures true;
    { int[] b = new int[3]; b[0] = 5; }
    //@ check x == 0;
  }

  // The statements are checked against the enclosing frame
  //@ requires a.length > 3;
  //@ assignable a[1];
  public void defaultInFrame(int /*@ non_null */ [] a) {
    int i = 0;
    //@ refining
    //@   ensures a[1] == 5;
    { i = 1; a[i] = 5; }
    //@ check a[1] == 5;
  }

  //@ assignable x;
  public void defaultOutside() {
    //@ refining
    //@   ensures true;
    { y = 5; } // ERROR y
  }

  public void everything() {
    int k = 0; x = 0;
    //@ refining
    //@   assignable \everything;
    //@   ensures true;
    { k = 1; x = 1; }
    //@ check k == 0; // ERROR
  }

  // ---- the invariants of an object that is changed only by calls still hold

  static public class Counter {
    //@ public invariant c >= 0;
    public int c;
    //@ public normal_behavior
    //@   assignable this.*;
    public void next() { c = 1; }
  }

  public void keptLoop(/*@ non_null */ Counter t) {
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies t.*;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) { t.next(); }
    //@ check t.c >= 0;
  }

  public void keptBlock(/*@ non_null */ Counter t) {
    //@ refining
    //@   assignable t.*;
    //@   ensures true;
    { t.next(); }
    //@ check t.c >= 0;
  }

  public void brokenLoop(/*@ non_null */ Counter t) {
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies t.*;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) { t.c = -1; }
    //@ check t.c >= 0; // ERROR
    t.c = 0;
  }

  public void brokenBefore(/*@ non_null */ Counter t) {
    t.c = -1;
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies t.*;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) { }
    //@ check t.c >= 0; // ERROR
    t.c = 0;
  }
}
