// A call havocs p.f for a formal p whose type is unrelated to the class of the callee, whatever the names of the
// formals and actuals are (#1373)
import java.util.List;

class P {
    public int f;
    //@ model public int g;
    public int h; //@ in g;
    public int[] a = new int[5]; //@ maps a[*] \into g;
}

class PS extends P {
    public int k; //@ in g;
}

class Un {
    public static P p = new P(); // same name as the formals: the formal hides it
    //@ assignable p.f;
    public static void set(P p) { p.f = 1; }
    //@ assignable p.f;
    public static void first(P p, P q) { p.f = 1; }
    //@ assignable p.g;
    public static void group(P p) { p.h = 1; }
    //@ assignable p.g;
    public void instance(P p) { p.h = 1; }
    //@ assignable p.g;
    public static void sub(PS p) { p.k = 1; }
    //@ assignable p.g;
    public static <T extends P> void typevar(T p) { p.h = 1; }
    //@ assignable list.values;
    public static void values(List<Integer> list) { list.clear(); }
}

public class TestJava {
    public static P r = new P();

    // (a) the caller's local has the formal's name
    public static void same(P p) {
        int o = p.f;
        Un.set(p);
        //@ check p.f == o; // ERROR
    }
    // (b) different names
    public static void different(P x) {
        int o = x.f;
        Un.set(x);
        //@ check x.f == o; // ERROR
    }
    // the caller's p is not the actual argument
    public static void other(P p, P x) {
        //@ assume p != x;
        int op = p.f;
        int ox = x.f;
        Un.set(x);
        //@ check p.f == op; // OK
        //@ check x.f == ox; // ERROR
    }
    // the actuals have the formals' names, swapped
    public static void swapped(P p, P q) {
        //@ assume p != q;
        int op = p.f;
        int oq = q.f;
        Un.first(q, p);
        //@ check p.f == op; // OK
        //@ check q.f == oq; // ERROR
    }
    // the formal, not the field Un.p, is changed
    public static void hidden(P x) {
        //@ assume x != Un.p;
        int o = Un.p.f;
        int ox = x.f;
        Un.set(x);
        //@ check Un.p.f == o; // OK
        //@ check x.f == ox; // ERROR
    }
    // the actual is a field of the caller's class
    public static void field() {
        int o = r.f;
        Un.set(r);
        //@ check r.f == o; // ERROR
    }

    // fields in a model field's data group
    public static void group(P x) {
        int o = x.h;
        int of = x.f;
        Un.group(x);
        //@ check x.f == of; // OK
        //@ check x.h == o; // ERROR
    }
    //@ requires x.a.length > 0;
    public static void maps(P x) {
        int o = x.a[0];
        Un.group(x);
        //@ check x.a[0] == o; // ERROR
    }
    public static void instance(Un u, P x) {
        int o = x.h;
        u.instance(x);
        //@ check x.h == o; // ERROR
    }
    public static void sub(PS x) {
        int o = x.k;
        Un.sub(x);
        //@ check x.k == o; // ERROR
    }
    public static void typevar(P x) {
        int o = x.h;
        Un.typevar(x);
        //@ check x.h == o; // ERROR
    }
    // a model field of an interface
    public static void values(List<Integer> x) {
        int o = x.size();
        Un.values(x);
        //@ check x.size() == o; // ERROR
    }

    // a field of an enclosing class
    public int v;
    public class Inner {
        //@ assignable v;
        public void set() { v = 1; }
        public void local() {
            int o = v;
            set();
            //@ check v == o; // ERROR
        }
    }

    // objectState, a field of Object, which is not a supertype of an interface
    public static void interfaceState(Counter x) {
        x.set(1);
        x.set(2);
        //@ check x.get() == 2; // OK
        //@ check false; // ERROR
    }
    public static void interfaceThrows(Counter x) {
        int o = x.get();
        try { x.set(-1); } catch (IllegalArgumentException e) { }
        //@ check x.get() == o; // OK
    }
    // a field of Object that is in objectState
    public static void interfaceObjectFields(Counter x) {
        //@ ghost \bigint o = x.uniqueHash();
        x.set(1);
        //@ check x.uniqueHash() == o; // ERROR
    }
}

interface Counter {
    //@ public normal_behavior
    //@   requires p >= 0;
    //@   assignable objectState;
    //@   ensures get() == p;
    //@ also public exceptional_behavior
    //@   requires p < 0;
    //@   assignable \nothing;
    //@   signals_only IllegalArgumentException;
    public void set(int p);
    //@ public normal_behavior
    //@   ensures true;
    //@ pure
    public int get();
}
