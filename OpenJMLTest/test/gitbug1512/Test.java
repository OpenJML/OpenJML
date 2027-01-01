// The value in the pre-state of a pure method that reads array elements (#1512)
public class Test {

    //@ spec_public
    private final int[] array = new int[3];

    //@ public normal_behavior
    //@   requires array.length == 3;
    //@   ensures \result == array[1];
    //@ spec_pure helper
    public int get() {
        return array[1];
    }

    //@ public normal_behavior
    //@   requires 0 <= i < array.length;
    //@   ensures \result == array[i];
    //@ spec_pure helper
    public int get(int i) {
        return array[i];
    }

    //@ public normal_behavior
    //@   requires array.length == 3 && get() < 100;
    //@   assignable array[1];
    //@   ensures get() == \old(get()) + 1;
    public void inc() {
        array[1]++;
    }

    //@ public normal_behavior
    //@   requires 0 <= i < array.length;
    //@   assignable array[i];
    //@   ensures \result == \old(get(i));
    //@   ensures get(i) == v;
    public int swap(int i, int v) {
        int old = array[i];
        array[i] = v;
        return old;
    }

    public static void client(Test t) {
        //@ assume t.array.length == 3 && t.get() == 5;
        t.inc();
        //@ assert t.get() == 6;
        int r = t.swap(1, 9);
        //@ assert r == 6 && t.get(1) == 9;
    }

    public static void feasible(Test t) {
        //@ assume t.array.length == 3 && t.get() == 5;
        t.inc();
        //@ assert false; // ERROR
    }

    public static void labels(Test t) {
        //@ assume t.array.length == 3 && t.get() < 90;
        before: {}
        t.inc();
        t.inc();
        //@ assert t.get() == \old(t.get(), before) + 2;
    }
}
