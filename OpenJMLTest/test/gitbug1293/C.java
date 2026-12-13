import java.util.ArrayList;

// The inferred frame of a loop without loop_writes includes what called methods write (#1293)
public class C<E> {
    public int f;
    public /*@ non_null @*/ C<E> g = this;
    public final /*@ non_null @*/ ArrayList<E> list = new ArrayList<E>();

    //@ public normal_behavior
    //@   assignable this.f;
    public void set(int v) { f = v; }

    //@ public normal_behavior
    //@   assignable a[*];
    public static void fill(int /*@ non_null @*/ [] a) {
        //@ loop_invariant 0 <= i <= a.length;
        //@ loop_writes i, a[*];
        //@ loop_decreases a.length - i;
        for (int i = 0; i < a.length; i++) a[i] = 0;
    }

    //@ public normal_behavior
    //@   requires 0 <= f < 10;
    //@   assignable this.f;
    //@   ensures f == \old(f) + 1;
    //@   ensures \result == (f < 10);
    public boolean step() { f++; return f < 10; }

    //@ public normal_behavior
    //@ pure
    public int get() { return f; }

    //@ public normal_behavior
    //@ pure
    public C() { f = 0; }

    public void noFrame() { }

    // implicit receiver
    //@ requires 0 <= n;
    //@ assignable this.f;
    public void implicitThis(int n) {
        //@ loop_invariant 0 <= i <= n;
        //@ loop_decreases n - i;
        for (int i = 0; i < n; i++) set(i);
    }

    // field receiver, as in sfbug402
    //@ requires a.length < 100 && list.containsNull;
    //@ assignable list.values;
    public void fieldReceiver(E[] a) {
        //@ loop_invariant list.containsNull;
        //@ loop_decreases a.length - \count;
        for (E e : a) list.add(e);
    }

    // local receiver declared before the loop and not reassigned in it
    //@ requires 0 <= n;
    //@ assignable g.f;
    public void stableLocal(int n) {
        C<E> c = g;
        //@ loop_invariant 0 <= i <= n;
        //@ loop_decreases n - i;
        for (int i = 0; i < n; i++) c.set(i);
    }

    // a frame naming a parameter of the callee
    //@ requires 0 <= n;
    //@ assignable arr[*];
    public void argument(int /*@ non_null @*/ [] arr, int n) {
        //@ loop_invariant 0 <= i <= n;
        //@ loop_decreases n - i;
        for (int i = 0; i < n; i++) fill(arr);
    }

    // call in the loop condition
    //@ requires 0 <= f < 10;
    //@ assignable this.f;
    public void inCondition() {
        //@ loop_invariant 0 <= f <= 10;
        //@ loop_decreases 10 - f;
        while (f < 10 && step()) { }
    }

    // nested loops
    //@ requires 0 <= n;
    //@ assignable this.f;
    public void nested(int n) {
        //@ loop_invariant 0 <= i <= n;
        //@ loop_decreases n - i;
        for (int i = 0; i < n; i++) {
            //@ loop_invariant 0 <= j <= n;
            //@ loop_decreases n - j;
            for (int j = 0; j < n; j++) set(j);
        }
    }

    // pure callees and constructors writing only the new object add nothing
    //@ requires 0 <= n;
    //@ assignable \nothing;
    public void pureAndNew(int n) {
        //@ loop_invariant 0 <= i <= n;
        //@ loop_decreases n - i;
        for (int i = 0; i < n; i++) {
            int k = get();
            C<E> x = new C<E>();
        }
    }

    // a receiver allocated in the loop needs no frame and gets no warning
    //@ requires 0 <= n;
    //@ assignable \nothing;
    public void freshLocal(int n) {
        //@ loop_invariant 0 <= i <= n;
        //@ loop_decreases n - i;
        for (int i = 0; i < n; i++) {
            C<E> x = new C<E>();
            x.set(i);
        }
    }

    // a receiver that varies with the iteration: warning, and the call is not allowed by the loop frame
    //@ assignable \everything;
    public void varyingReceiver(C<E> /*@ non_null @*/ [] a) {
        //@ loop_invariant 0 <= i <= a.length;
        //@ loop_decreases a.length - i;
        for (int i = 0; i < a.length; i++) {
            if (a[i] != null) a[i].set(i);
        }
    }

    // a local declared in the loop that may alias an existing object: warning, as above
    //@ requires 0 <= n;
    //@ assignable \everything;
    public void aliasLocal(int n) {
        //@ loop_invariant 0 <= i <= n;
        //@ loop_decreases n - i;
        for (int i = 0; i < n; i++) {
            C<E> x = g;
            x.set(i);
        }
    }

    // a callee with no assignable clause: only the existing implicit-everything warning
    //@ requires 0 <= n;
    //@ assignable \everything;
    public void calleeEverything(int n) {
        //@ loop_invariant 0 <= i <= n;
        //@ loop_decreases n - i;
        for (int i = 0; i < n; i++) noFrame();
    }
}
