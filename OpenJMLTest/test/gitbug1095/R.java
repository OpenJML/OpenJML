// A conditional or short-circuit expression inside \old in a postcondition (#1095)
public class R {
    public boolean b, c;
    public int x;
    //@ public model int sz;

    //@ public normal_behavior
    //@   assignable b;
    //@   ensures \result == \old(b ? 5 : 6);
    public long m5() { long r = b ? 5 : 6; b = !b; return r; }

    //@ public normal_behavior
    //@   assignable b;
    //@   ensures \result == \old(b ? 5 : 6);
    public long m6() { b = !b; return b ? 5 : 6; } // ERROR: postcondition

    public void t5() {
        b = true;
        long r = m5();
        //@ assert r == 5;
        //@ assert r == 6; // ERROR
    }

    //@ public normal_behavior
    //@   assignable x;
    //@   ensures x == \old(b ? 1 : 2);
    //@ skipesc
    public void mf() {}

    public void tf(R q) {
        boolean bb = q.b;
        q.mf();
        //@ assert q.x == (bb ? 1 : 2);
    }

    //@ public normal_behavior
    //@   assignable sz;
    //@   ensures sz == \old(b ? 1 : 2);
    //@ skipesc
    public void mm() {}

    public void tm(R q) {
        boolean bb = q.b;
        q.mm();
        //@ assert q.sz == (bb ? 1 : 2);
    }

    //@ public normal_behavior
    //@   assignable b;
    //@   ensures b == \old(b || c);
    //@ skipesc
    public void mo() {}

    public void to(R q) {
        boolean bb = q.b, cc = q.c;
        q.mo();
        //@ assert q.b == (bb || cc);
    }

    //@ public normal_behavior
    //@   assignable b;
    //@   ensures b == \old(b && c);
    //@ skipesc
    public void ma() {}

    public void ta(R q) {
        boolean bb = q.b, cc = q.c;
        q.ma();
        //@ assert q.b == (bb && cc);
    }
}
