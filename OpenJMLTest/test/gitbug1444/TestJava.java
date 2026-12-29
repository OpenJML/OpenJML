public class TestJava {

  static public class N { public int v; }
  static public class O {
    //@ public model \datagroup og;
    public int v; //@ in og;
    public int w;
  }
  //@ public model \datagroup g;
  //@ public model \datagroup h; //@ in g;
  public int x; //@ in g;
  public int z; //@ in h;
  public int y;
  //@ public static model \datagroup sg;
  public static int sx; //@ in sg;
  //@ public model int m; //@ in g;
  public int mx; //@ in m;
  //@ public model \datagroup ga;
  public final int /*@ non_null */ [] a = new int[3]; //@ maps a[*] \into ga;
  //@ public model \datagroup gn;
  public final /*@ non_null */ N n = new N(); //@ maps n.v \into gn;

  //@ public normal_behavior
  //@   reads x;
  //@ pure
  public int getX() { return x; }

  //@ public normal_behavior
  //@   assignable g;
  public void callee() { x = 5; }

  public void loopGroup() {
    x = 0; y = 0;
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies g;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) { }
    //@ check y == 0;
    //@ check x == 0; // ERROR
  }

  public void havocGroup() {
    x = 0; y = 0;
    //@ havoc g;
    //@ check y == 0;
    //@ check x == 0; // ERROR
  }

  public void blockGroup() {
    x = 0; y = 0;
    //@ refining
    //@   assignable g;
    //@   ensures true;
    { }
    //@ check y == 0;
    //@ check x == 0; // ERROR
  }

  public void loopNested() {
    z = 0; y = 0;
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies g;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) { }
    //@ check y == 0;
    //@ check z == 0; // ERROR
  }

  public void havocNested() {
    z = 0; y = 0;
    //@ havoc g;
    //@ check y == 0;
    //@ check z == 0; // ERROR
  }

  public void blockNested() {
    z = 0; y = 0;
    //@ refining
    //@   assignable g;
    //@   ensures true;
    { }
    //@ check y == 0;
    //@ check z == 0; // ERROR
  }

  public void loopStatic() {
    sx = 0; y = 0;
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies sg;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) { }
    //@ check y == 0;
    //@ check sx == 0; // ERROR
  }

  public void havocStatic() {
    sx = 0; y = 0;
    //@ havoc sg;
    //@ check y == 0;
    //@ check sx == 0; // ERROR
  }

  public void blockStatic() {
    sx = 0; y = 0;
    //@ refining
    //@   assignable sg;
    //@   ensures true;
    { }
    //@ check y == 0;
    //@ check sx == 0; // ERROR
  }

  public void loopOther(/*@ non_null */ O o) {
    o.v = 0; o.w = 0;
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies o.og;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) { }
    //@ check o.w == 0;
    //@ check o.v == 0; // ERROR
  }

  public void havocOther(/*@ non_null */ O o) {
    o.v = 0; o.w = 0;
    //@ havoc o.og;
    //@ check o.w == 0;
    //@ check o.v == 0; // ERROR
  }

  public void blockOther(/*@ non_null */ O o) {
    o.v = 0; o.w = 0;
    //@ refining
    //@   assignable o.og;
    //@   ensures true;
    { }
    //@ check o.w == 0;
    //@ check o.v == 0; // ERROR
  }

  public void loopOtherWild(/*@ non_null */ O o) {
    o.v = 0; y = 0;
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies o.*;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) { }
    //@ check y == 0;
    //@ check o.v == 0; // ERROR
  }

  public void havocOtherWild(/*@ non_null */ O o) {
    o.v = 0; y = 0;
    //@ havoc o.*;
    //@ check y == 0;
    //@ check o.v == 0; // ERROR
  }

  public void blockOtherWild(/*@ non_null */ O o) {
    o.v = 0; y = 0;
    //@ refining
    //@   assignable o.*;
    //@   ensures true;
    { }
    //@ check y == 0;
    //@ check o.v == 0; // ERROR
  }

  //@ requires a.length == 3;
  public void loopMapsArray() {
    a[0] = 0; y = 0;
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies ga;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) { }
    //@ check y == 0;
    //@ check a[0] == 0; // ERROR
  }

  //@ requires a.length == 3;
  public void havocMapsArray() {
    a[0] = 0; y = 0;
    //@ havoc ga;
    //@ check y == 0;
    //@ check a[0] == 0; // ERROR
  }

  //@ requires a.length == 3;
  public void blockMapsArray() {
    a[0] = 0; y = 0;
    //@ refining
    //@   assignable ga;
    //@   ensures true;
    { }
    //@ check y == 0;
    //@ check a[0] == 0; // ERROR
  }

  public void loopMapsField() {
    n.v = 0; y = 0;
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies gn;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) { }
    //@ check y == 0;
    //@ check n.v == 0; // ERROR
  }

  public void havocMapsField() {
    n.v = 0; y = 0;
    //@ havoc gn;
    //@ check y == 0;
    //@ check n.v == 0; // ERROR
  }

  public void blockMapsField() {
    n.v = 0; y = 0;
    //@ refining
    //@   assignable gn;
    //@   ensures true;
    { }
    //@ check y == 0;
    //@ check n.v == 0; // ERROR
  }

  public void loopModelOf() {
    y = 0; //@ ghost int k = m;
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies mx;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) { }
    //@ check y == 0;
    //@ check m == k; // ERROR
  }

  public void havocModelOf() {
    y = 0; //@ ghost int k = m;
    //@ havoc mx;
    //@ check y == 0;
    //@ check m == k; // ERROR
  }

  public void blockModelOf() {
    y = 0; //@ ghost int k = m;
    //@ refining
    //@   assignable mx;
    //@   ensures true;
    { }
    //@ check y == 0;
    //@ check m == k; // ERROR
  }

  public void loopMethod() {
    x = 0; y = 0; //@ ghost int k = getX();
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies g;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) { }
    //@ check y == 0;
    //@ check getX() == k; // ERROR
  }

  public void havocMethod() {
    x = 0; y = 0; //@ ghost int k = getX();
    //@ havoc g;
    //@ check y == 0;
    //@ check getX() == k; // ERROR
  }

  public void blockMethod() {
    x = 0; y = 0; //@ ghost int k = getX();
    //@ refining
    //@   assignable g;
    //@   ensures true;
    { }
    //@ check y == 0;
    //@ check getX() == k; // ERROR
  }

  // The inferred frame of the loop is the frame of the callee
  public void inferredLoop() {
    x = 0; y = 0;
    //@ maintaining 0 <= i <= 2;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) { callee(); }
    //@ check y == 0;
    //@ check x == 0; // ERROR
  }
}
