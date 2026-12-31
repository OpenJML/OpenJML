// A frame condition t.*, where the type of t is a type variable (#1513)
public class Test<T, U extends Test.Cell> {

    public static class Cell {
        public int f;
    }

    //@ public normal_behavior
    //@   assignable t.*;
    public void set(T t) {
    }

    //@ public normal_behavior
    //@   assignable u.*;
    //@   ensures u.f == 3;
    public void setBound(U u) {
        u.f = 3;
    }

    public static void client(Test<Cell, Cell> t, Cell c, Cell d) {
        //@ assume c != d;
        c.f = 1;
        d.f = 1;
        t.setBound(c);
        //@ assert c.f == 3 && d.f == 1;
        t.set(d); // d.f may change, but that is not known here: the frame is expanded by the bound of T (#1302)
        //@ assert c.f == 3;
    }

    public static void feasible(Test<Cell, Cell> t, Cell c) {
        t.setBound(c);
        t.set(c);
        //@ assert false; // ERROR
    }
}
