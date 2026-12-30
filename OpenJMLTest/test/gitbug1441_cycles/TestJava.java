// Groups that contain themselves by way of maps clauses: a list, a tree, and two classes that refer to each other (#1441)
public class TestJava {
    static class Node {
        //@ public model \datagroup g;
        public int v; //@ in g;
        public int w;
        public /*@ nullable */ Node next; //@ maps next.g \into g;

        //@ public normal_behavior
        //@   assignable g;
        public void change() { v = 1; }

        //@ public normal_behavior
        //@   assignable g;
        public void changeOther(Node n) { n.v = 1; } // ERROR: n may be any node

        //@ public normal_behavior
        //@   requires next != null;
        //@   assignable g;
        public void changeNext() { next.v = 1; }

        //@ public normal_behavior
        //@   reads g, next;
        //@ pure
        public int read() { return next == null ? v : next.v; }
    }

    static void first(Node n) {
        int s = n.v; int t = n.w;
        n.change();
        //@ check n.w == t;
        //@ check n.v == s; // ERROR
    }
    //@ requires n.next != null && n.next != n;
    static void second(Node n) {
        int s = n.next.v;
        n.change();
        //@ check n.next.v == s; // ERROR
    }
    //@ requires n.next != null && n.next.next != null && n.next.next.next != null;
    //@ requires \distinct(n, n.next, n.next.next, n.next.next.next);
    static void fourth(Node n) {
        int s = n.next.next.next.v; int t = n.next.next.next.w;
        n.change();
        //@ check n.next.next.next.w == t;
        //@ check n.next.next.next.v == s; // ERROR
    }
    //@ requires n.next == null && m != n;
    static void noNext(Node n, Node m) {
        int s = m.v;
        n.change();
        //@ check m.v == s;
    }
    //@ requires n.next != null && n.next.next != null && n.next.next.next != null;
    //@ requires \distinct(n, n.next, n.next.next, n.next.next.next);
    static void reads(Node n) {
        int a = n.read();
        n.next.next.next.v = 5;
        int b = n.read();
        //@ check a == b; // ERROR
    }
    static void readsOther(Node n) {
        int a = n.read();
        n.w = 5;
        int b = n.read();
        //@ check a == b;
    }
    //@ requires n.next != null && n.next.next != null;
    //@ requires \distinct(n, n.next, n.next.next);
    static void block(Node n) {
        int s = n.next.next.v;
        //@ refining
        //@   assignable n.g;
        //@   ensures true;
        { n.change(); }
        //@ check n.next.next.v == s; // ERROR
    }

    static class ANode {
        //@ public model \datagroup g;
        public final int[] a = new int[1]; //@ maps a[*] \into g;
        //@ public invariant a.length == 1;
        public /*@ nullable */ ANode next; //@ maps next.g \into g;
        //@ public normal_behavior
        //@   assignable g;
        public void change() { a[0] = 1; }
    }
    //@ requires n.next != null && n.next.next != null;
    //@ requires \distinct(n.a, n.next.a, n.next.next.a);
    static void arrays(ANode n) {
        int[] a = n.next.next.a;
        //@ assume a.length == 1;
        int s = a[0];
        n.change();
        //@ check a[0] == s; // ERROR
    }

    static class P {
        //@ public model \datagroup p;
        public int pv; //@ in p;
        public /*@ nullable */ Q q; //@ maps q.g \into p;
        //@ public normal_behavior
        //@   assignable p;
        public void change() { pv = 1; }
    }
    static class Q {
        //@ public model \datagroup g;
        public int qv; //@ in g;
        public /*@ nullable */ P back; //@ maps back.p \into g;
    }
    //@ requires p.q != null && p.q.back != null && p.q.back != p && p.q.back.q != null && p.q.back.q != p.q;
    static void mutual(P p) {
        int s = p.q.back.q.qv;
        p.change();
        //@ check p.q.back.q.qv == s; // ERROR
    }
}
