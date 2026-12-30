public abstract class A {
    //@ public normal_behavior
    //@   ensures true;
    //@ model public pure int mm() { return 5; }
    //@ public normal_behavior
    //@   ensures true;
    //@ model public pure int nobody();
    //@ public normal_behavior
    //@   ensures true;
    //@ model public abstract pure int abs();
}
