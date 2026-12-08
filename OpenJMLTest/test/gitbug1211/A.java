// RAC makes the actual call of an inline method rather than inlining its body (#1211)
class Q {
    public int k = 3;

    //@ public normal_behavior
    //@   ensures \result == k;
    //@ pure
    public int get3() { return k; }

    // The body calls another instance method of the receiver
    //@ public normal_behavior
    //@   ensures \result == k;
    //@ pure inline
    public final int get0() { return get3(); }

    // The body reads only a field
    //@ public normal_behavior
    //@   ensures \result == k;
    //@ pure inline
    public final int getk() { return k; }

    // The body has a side effect, which must happen once
    //@ public normal_behavior
    //@   assigns k;
    //@   ensures k == \old(k) + 1;
    //@ inline
    public final void inc() { k++; }
}

public class A {
    public static void main(String[] args) {
        Q q = new Q();
        System.out.println("get0 " + q.get0());
        System.out.println("getk " + q.getk());
        q.inc();
        System.out.println("k " + q.k);
    }
}
