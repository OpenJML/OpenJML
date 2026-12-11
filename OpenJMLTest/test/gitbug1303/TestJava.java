// A call that assigns a member of a model field's group must havoc the model field,
// even without a represents clause (#1303)
public class TestJava {
    //@ public model int uh;
    //@ public model \datagroup eqS; //@ in uh;
    //@ spec_public
    int k; //@ in uh;
    //@ spec_public
    int j; //@ in eqS;

    //@ public normal_behavior
    //@   assignable k;
    //@   ensures k == v;
    public void setK(int v) { k = v; }

    //@ public normal_behavior
    //@   assignable j;
    //@   ensures j == v;
    public void setJ(int v) { j = v; }

    //@ public normal_behavior
    //@   assignable uh;
    public void setUh() { }

    // a member of uh, written by a call
    public static void callDirect(TestJava x) {
        //@ ghost int u = x.uh;
        x.setK(x.k == 0 ? 1 : 0);
        //@ check x.uh == u;   // ERROR
    }

    // a member of uh through the data group eqS, written by a call
    public static void callTrans(TestJava x) {
        //@ ghost int u = x.uh;
        x.setJ(x.j == 0 ? 1 : 0);
        //@ check x.uh == u;   // ERROR
    }

    // a member of uh, assigned in the body
    public void assignDirect() {
        //@ ghost int u = this.uh;
        k = (k == 0 ? 1 : 0);
        //@ check this.uh == u;   // ERROR
    }

    // uh itself, written by a call
    public static void callGroup(TestJava x) {
        //@ ghost int u = x.uh;
        x.setUh();
        //@ check x.uh == u;   // ERROR
    }

    // another object's member, written by a call
    public static void other(TestJava x, TestJava y) {
        //@ assume x != y;
        //@ ghost int u = x.uh;
        y.setK(5);
        //@ check x.uh == u;
    }

    // The example in #1303: the member is declared in a subclass
    static class Base {
        //@ public model \bigint uh;
        //@ public model \datagroup eqS; in uh;
    }
    static class Elem extends Base {
        //@ spec_public
        int k; //@ in eqS;
        //@ public normal_behavior
        //@   assignable k;
        //@   ensures k == v;
        public void set(int v) { k = v; }
    }
    public static void member(Elem x) {
        //@ ghost \bigint u = x.uh;
        x.set(x.k == 0 ? 1 : 0);
        //@ check x.uh == u;   // ERROR
    }
}
