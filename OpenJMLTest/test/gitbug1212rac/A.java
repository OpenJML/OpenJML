// RAC of \invariant_for of a field whose type's invariant mentions \invariant_for again (#1212)
class N {
    public /*@ nullable */ N next;
    public int k;
    //@ public invariant k >= 0;
    //@ public invariant next != null ==> \invariant_for(next);

    //@ pure
    public int get() { return k; }
}

public class A {
    public static void main(String[] args) {
        N a = new N();
        N b = new N();
        a.next = b;
        b.k = 2;
        System.out.println("get " + a.get());
        //@ ghost boolean ok = \invariant_for(a);
        //@ set System.out.println("ok " + ok);
        b.k = -1;
        //@ ghost boolean notok = \invariant_for(a);
        //@ set System.out.println("notok " + notok);
    }
}
