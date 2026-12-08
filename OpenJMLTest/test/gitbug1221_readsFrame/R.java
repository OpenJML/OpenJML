// A spec_pure method keeps its value across heap updates disjoint from its reads clause (#1221)
public class R {
    public int x;
    public static int y;
    public static int z;
    public static final int[] T = {0, 1};
    //@ public static model \datagroup g;
    public static int w; //@ in g;

    //@ public normal_behavior
    //@   reads y;
    public static /*@ spec_pure helper */ boolean f() { return y == 0; }

    //@ public normal_behavior
    //@   requires 0 <= i < 2;
    //@   reads T, T[*];
    public static /*@ spec_pure helper */ boolean a(int i) { return T[i] == 1; }

    //@ public normal_behavior
    //@   reads g;
    public static /*@ spec_pure helper */ boolean d() { return w == 0; }

    //@ public normal_behavior
    //@   assignable this.x;
    public void set() { x = 5; }

    public void fieldWrite(R c) {
        //@ assume f();
        c.x = 5;
        //@ assert f();
    }

    public void call(R c) {
        //@ assume f();
        c.set();
        //@ assert f();
    }

    public void otherArray() {
        int[] fresh = new int[2];
        //@ assume a(1);
        fresh[0] = 7;
        //@ assert a(1);
    }

    public void datagroup(R c) {
        //@ assume d();
        c.x = 5;
        z = 3;
        //@ assert d();
    }

    public void branches(R c, boolean b) {
        //@ assume f();
        if (b) c.x = 1; else z = 2;
        c.x = 3;
        //@ assert f();
    }

    public void chainWrite(R c) {
        //@ assume f();
        c.x = 5;
        y = 1;
        z = 2;
        //@ assert f(); // ERROR - y is written on the path
    }

    public void readWrite() {
        //@ assume f();
        y = 1;
        //@ assert f(); // ERROR - y is read by f
    }

    public void arrayWrite() {
        //@ assume a(1);
        T[1] = 7;
        //@ assert a(1); // ERROR - T[*] is read by a
    }

    public void datagroupWrite() {
        //@ assume d();
        w = 1;
        //@ assert d(); // ERROR - w is in g
    }
}
