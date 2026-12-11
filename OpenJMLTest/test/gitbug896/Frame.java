// #896: frames are per spec case: a call's value is unchanged when that case's precondition holds
// and nothing in that case's reads set was written
public class Frame {
    public boolean flag;
    public int x, y, z, w;

    //@ public normal_behavior
    //@   requires flag;
    //@   reads flag, x;
    //@ also public normal_behavior
    //@   requires !flag;
    //@   reads flag, y;
    //@ pure
    public int g() { return flag ? x : y; }

    // No ensures, so only a frame can prove the asserts.
    // Mutually exclusive cases: a write disjoint from the active case's reads keeps the value
    //@ requires !flag;
    //@ assignable x;
    public void m1() {
        int a = g();
        x = 5;
        //@ assert g() == a;  // OK
    }

    // Writing a location in every case's reads gives no frame
    //@ requires flag && x == 1 && y == 2;
    //@ assignable flag;
    public void m2() {
        int a = g();
        flag = false;
        //@ assert g() == a;  // ERROR
    }

    //@ public normal_behavior
    //@   requires i > 0;
    //@   reads x;
    //@ also public normal_behavior
    //@   requires i <= 0;
    //@ pure
    public int p(int i) { return x; }

    // A case without reads (\everything) does not cancel another case's frame
    //@ requires j > 0;
    //@ assignable w;
    public void m3(int j) {
        int a = p(j);
        w = 5;
        //@ assert p(j) == a;  // OK
    }

    // ... but gives no frame when it is the active case
    //@ requires j <= 0;
    //@ assignable w;
    public void m4(int j) {
        int a = p(j);
        w = 5;
        //@ assert p(j) == a;  // ERROR
    }
}
