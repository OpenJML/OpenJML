import p.Generic;

// Enums, annotation types, generic and nested classes, a named package, and a default constructor
@Note(4)
public class UseKinds {
    public void enums() {
        int k = Color.RED.h();
        //@ assert k > 0;
        //@ assert Color.RED != Color.GREEN;
        k = Op.PLUS.h();
        //@ assert k > 0;
    }

    public void generics(Generic<String> g, Generic.Q<String> q) {
        int k = g.three();
        //@ assert k == 3;
        k = q.d();
        //@ assert k == 5;
        Generic<String>.Inner i = g.new Inner(4);
        //@ assert i.q == 4;
    }

    public void constructor() {
        Object o = new Generic<String>();
    }
}
