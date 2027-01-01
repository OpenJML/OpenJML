public class A {
    //@ public normal_behavior ensures \result == 5;
    //@ model public pure int mm() { return 5; }

    //@ public ghost int g = 7;
    /*@ spec_public */ private int f = 8;
    /*@ spec_protected */ private int h = 9;

    //@ public normal_behavior ensures \result == f;
    //@ pure
    public int f() { return f; }
}
