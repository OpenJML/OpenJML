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

  // ---- without an assignable clause, the frame is what the statements write

  public void inferField() {
    x = 0; y = 0;
    //@ refining
    //@   ensures true;
    { x = 5; }
    //@ check y == 0;
    //@ check x == 0; // ERROR
  }

  public void inferLocal() {
    int k = 0; int j = 0;
    //@ refining
    //@   ensures true;
    { k = 5; int i = 0; i++; }
    //@ check j == 0;
    //@ check k == 0; // ERROR
  }

  public void inferCall() {
    x = 0; y = 0;
    //@ refining
    //@   ensures true;
    { callee(); }
    //@ check y == 0;
    //@ check x == 0; // ERROR
  }

  //@ requires a.length > 3 && b.length > 3;
  public void inferArray(int /*@ non_null */ [] a, int /*@ non_null */ [] b) {
    a[0] = 0; a[1] = 0; b[0] = 7;
    //@ refining
    //@   ensures true;
    { a[0] = 5; }
    //@ check a[1] == 0;
    //@ check a[0] == 0; // ERROR
  }

  // The object written is not the one n denotes at the beginning of the block
  //@ requires n.next != null && n.next != n;
  public void inferMoved(/*@ non_null */ Node n) {
    n.next.v = 0; y = 0;
    //@ ghost Node nn = n.next;
    //@ refining
    //@   ensures true;
    { n = n.next; n.v = 5; }
    //@ check y == 0;
    //@ check nn.v == 0; // ERROR
  }

  public /*@ nullable */ Node link;
  //@ public normal_behavior
  //@   requires link != null;
  //@   assignable link.v;
  public void writeLink() { link.v = 5; }

  // The callee writes link.v for the value of link at the call
  public void inferCallMoved(/*@ non_null */ Node n) {
    n.v = 0; link = null;
    //@ refining
    //@   ensures true;
    { link = n; writeLink(); }
    //@ check n.v == 0; // ERROR
  }

  public void inferLocalArray() {
    x = 0;
    //@ refining
    //@   ensures true;
    { int[] b = new int[3]; b[0] = 5; }
    //@ check x == 0;
  }

  // The frame inferred for the summary is not itself checked, only the statements are
  //@ requires a.length > 3;
  //@ assignable a[1];
  public void inferInFrame(int /*@ non_null */ [] a) {
    int i = 0;
    //@ refining
    //@   ensures a[1] == 5;
    { i = 1; a[i] = 5; }
    //@ check a[1] == 5;
  }

  //@ assignable x;
  public void inferOutside() {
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
