package dmz2;

// Traces through model fields: the constructor's postcondition about 'loaded'
// fails, and only the represents clause connects it to the code
public class Cash {
  private final int my_amount; //@ in amount;
  //@ public model int amount;
  //@ private represents amount = my_amount;
  //@ public invariant 0 < amount;

  private boolean my_loaded; //@ in loaded;
  //@ public model boolean loaded;
  //@ private represents loaded = my_loaded;
  //@ public constraint \old(loaded) ==> loaded;

  //@ requires 0 < the_amount;
  //@ ensures amount == the_amount;
  //@ ensures !loaded;
  //@ pure
  public Cash(final int the_amount) {
    my_amount = the_amount;
    my_loaded = the_amount > 100; // ERROR - loaded must start false
  }

  //@ ensures \result == amount;
  public /*@ pure */ int amount() {
    return my_amount;
  }

  //@ requires !loaded;
  //@ assignable loaded;
  //@ ensures loaded;
  public void setLoaded() {
    my_loaded = true;
  }
}
