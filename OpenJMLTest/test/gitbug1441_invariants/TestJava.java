// A call keeps the invariants of the objects that maps clauses link to its frame, if they held before it and it is not a helper (#1441)
public class TestJava {
    static class Cell { public int state; //@ in objectState;
        //@ public invariant state >= 0;
    }
    static class Mid { public Cell in = new Cell(); //@ maps in.objectState \into objectState;
    }
    static class C {
        //@ public model \datagroup g;
        public Mid mid = new Mid(); //@ maps mid.objectState \into g;
        //@ assignable g;
        //@ skipesc
        public void change() { }
        //@ assignable g;
        //@ skipesc
        //@ helper
        public final void help() { }
    }
    static void kept(C c) { //@ assume c.mid.in.state >= 0;
        c.change();
        //@ check c.mid.in.state >= 0; // ok
    }
    static void broken(C c) { //@ assume c.mid.in.state < 0;
        c.change();
        //@ check c.mid.in.state >= 0; // ERROR
        //@ check false; // ERROR
    }
    static void helper(C c) { //@ assume c.mid.in.state >= 0;
        c.help();
        //@ check c.mid.in.state >= 0; // ERROR
    }
    //@ requires c.mid.in.state >= 0;
    static void two(C c) { c.change(); c.change();
        //@ check c.mid.in.state >= 0; // ok
    }
}
