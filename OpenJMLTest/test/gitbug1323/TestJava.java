// A pure method's value at an argument survives a chain of calls whose writes are disjoint from its reads,
// even when an intermediate state uses the method only at another argument
class Elem {
    public int x;
    //@ public normal_behavior
    //@   reads this.x;
    //@ public model pure int val();
}

abstract class Box {
    public int y;

    //@ public normal_behavior
    //@   assignable this.y;
    //@   ensures y == k.val();
    public abstract void put(Elem k);

    //@ public normal_behavior
    //@   assignable this.y;
    public void touch() { y = 0; }
}

public class TestJava {
    public void chain(Box b, Elem k, Elem j) {
        //@ ghost int h = j.val();
        b.put(k);
        b.touch();
        //@ assert h == j.val(); // OK
    }

    public void chainMentioned(Box b, Elem k, Elem j) {
        //@ ghost int h = j.val();
        b.put(k);
        //@ assert h == j.val(); // OK
        b.touch();
        //@ assert h == j.val(); // OK
    }

    public void twoCalls(Box b, Elem k, Elem j) {
        //@ ghost int h = j.val();
        b.touch();
        b.touch();
        //@ assert h == j.val(); // OK
    }

    public void changed(Box b, Elem k, Elem j) {
        //@ ghost int h = j.val();
        b.put(k);
        j.x = 0;
        //@ assert h == j.val(); // ERROR
    }
}
