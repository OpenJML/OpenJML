// A field 'in' an instance model field of an interface is assignable wherever that model field is (#1347)
interface GI<T> {
    //@ model instance int v;
}

interface NI {
    //@ model instance int w;
}

abstract class GC implements GI<Integer>, NI {
    public int f; //@ in v;
    public int g; //@ in w;

    //@ requires f < Integer.MAX_VALUE;
    //@ assignable v;
    //@ ensures f == \old(f) + 1;
    public void m() { f++; }

    //@ requires g < Integer.MAX_VALUE;
    //@ assignable w;
    //@ ensures g == \old(g) + 1;
    public void n() { g++; }
}

public class G {
    public static void m(GC c) {
        //@ assume c.f < Integer.MAX_VALUE;
        c.m();
        //@ check false; // reported: reachable
    }

    public static void n(GC c) {
        //@ assume c.g < Integer.MAX_VALUE;
        c.n();
        //@ check false; // reported: reachable
    }
}
