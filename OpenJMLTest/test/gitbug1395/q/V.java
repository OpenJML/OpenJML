package q;

import p.L;

// Issue #1395: p.L is a binary class with specs in specs/p/L.jml; the calls compile and run without precondition
// reports. S is a source class with the same kind of precondition.
public class V {
    public static void main(String... args) {
        L x = new L();
        x.m();
        x.n();
        x.k();
        new S().m();
        System.out.println("END");
    }
}

class S {
    //@ public model nullable String _m;
    //@ public static model pure helper boolean f(nullable String s);

    //@ public normal_behavior
    //@   requires _m != null && f(_m);
    public void m() {}
}
