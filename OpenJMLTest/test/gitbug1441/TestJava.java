import java.io.*;

// A group of another object that a maps clause puts into a group stands for the fields in it (#1441)
public class TestJava {
    static class Cell {
        public int state; //@ in objectState;
        public int other;
        //@ public invariant state >= 0;
    }
    static class Mid {
        public final Cell in = new Cell(); //@ maps in.objectState \into objectState;
        public final int[] arr = new int[2]; //@ maps arr[*] \into objectState;
        //@ public invariant arr.length == 2;
    }
    static class Counter {
        //@ public model \datagroup count; in objectState;
        public final Cell cell = new Cell(); //@ maps cell.objectState \into count;
        //@ public model \datagroup deep;
        public final Mid mid = new Mid(); //@ maps mid.objectState \into deep;
        public int plain;

        //@ public normal_behavior
        //@   assignable count;
        public void change() { cell.state = 1; }

        //@ public normal_behavior
        //@   assignable objectState;
        public void changeAll() { cell.state = 1; }

        //@ public normal_behavior
        //@   assignable deep;
        public void changeDeep() { mid.in.state = 1; mid.arr[0] = 1; } // OK: in the frame

        //@ public normal_behavior
        //@   assignable count;
        public void frame() { mid.in.state = 1; } // ERROR: not in the frame

        //@ public normal_behavior
        //@   reads deep;
        //@ pure
        public int readDeep() { return mid.in.state; } // OK: in the frame

        //@ public normal_behavior
        //@   requires b;
        //@   assignable count;
        //@ also public normal_behavior
        //@   requires !b;
        //@   assignable \nothing;
        public void cases(boolean b) { if (b) cell.state = 1; }
    }

    static void call(Counter c) {
        int s = c.cell.state; int t = c.cell.other;
        c.change();
        //@ check c.cell.other == t;
        //@ check c.cell.state == s; // ERROR
    }
    static void callAll(Counter c) {
        int s = c.cell.state;
        c.changeAll();
        //@ check c.cell.state == s; // ERROR
    }
    static void callDeep(Counter c) {
        int s = c.mid.in.state;
        c.changeDeep();
        //@ check c.mid.in.state == s; // ERROR
    }
    static void callDeepArray(Counter c) {
        //@ assume c.mid.arr.length == 2;
        int s = c.mid.arr[0];
        c.changeDeep();
        //@ check c.mid.arr[0] == s; // ERROR
    }
    //@ requires d != c.cell;
    static void unrelated(Counter c, Cell d) {
        int s = d.state;
        c.change();
        //@ check d.state == s;
    }
    static void casesTrue(Counter c) {
        int s = c.cell.state;
        c.cases(true);
        //@ check c.cell.state == s; // ERROR
    }
    static void casesFalse(Counter c) {
        int s = c.cell.state;
        c.cases(false);
        //@ check c.cell.state == s;
    }
    static void havocStatement(Counter c) {
        int s = c.cell.state;
        //@ havoc c.count;
        //@ check c.cell.state == s; // ERROR
    }
    static void loop(Counter c) {
        int s = c.cell.state;
        //@ loop_invariant 0 <= i <= 3;
        //@ loop_assigns i, c.count;
        //@ loop_decreases 3-i;
        for (int i = 0; i < 3; i++) { c.change(); }
        //@ check c.cell.state == s; // ERROR
    }
    static void block(Counter c) {
        int s = c.cell.state;
        //@ refining
        //@   assignable c.count;
        //@   ensures true;
        { c.change(); }
        //@ check c.cell.state == s; // ERROR
    }
    // A pure method keeps its value only if nothing in its reads clause, at any level, is written
    //@ requires (Object)c.mid != (Object)c.mid.in;
    static void reads(Counter c) {
        int a = c.readDeep();
        c.mid.in.state = 5;
        int b = c.readDeep();
        //@ check a == b; // ERROR
    }
    static void readsOther(Counter c) {
        int a = c.readDeep();
        c.plain = 5;
        int b = c.readDeep();
        //@ check a == b;
    }

    // The invariants of the objects that a call may change hold after it, also those of final fields
    static class Sub extends Counter {
        //@ also public normal_behavior
        //@   assignable count;
        public void change() { cell.state = 2; }
    }
    static void invariant(Counter c) {
        c.change();
        //@ check c.cell.state >= 0;
    }
    static void invariantInherited(Sub c) {
        c.change();
        //@ check c.cell.state >= 0; // ERROR: not known before the call, and at its exit Sub.change is not checked for the object of an inherited field
    }
    static void parameter(Counter c, Cell d) {
        c.change();
        //@ check d.state >= 0;
    }

    // A model field with a value, in an object that is itself mapped
    static class Tally {
        //@ public model int total;
        public final Cell cell = new Cell(); //@ maps cell.objectState \into total;
    }
    static class Board {
        //@ public model \datagroup scores;
        public final Tally tally = new Tally(); //@ maps tally.total \into scores;
        //@ public normal_behavior
        //@   assignable scores;
        public void change() { tally.cell.state = 1; }
    }
    static void value(Board b) {
        int s = b.tally.cell.state;
        b.change();
        //@ check b.tally.cell.state == s; // ERROR
    }

    // A new object that is linked to one that is not new, by way of several objects
    static class Link1 {
        //@ public model \datagroup g;
        public final Cell c; //@ maps c.objectState \into g;
        //@ public normal_behavior
        //@   ensures this.c == c;
        //@ pure
        public Link1(Cell c) { this.c = c; }
    }
    static class Link2 {
        //@ public model \datagroup g;
        public final Link1 l; //@ maps l.g \into g;
        //@ public normal_behavior
        //@   ensures this.l == l;
        //@ pure
        public Link2(Link1 l) { this.l = l; }
    }
    static class Link3 {
        //@ public model \datagroup g;
        public final Link2 l; //@ maps l.g \into g;
        //@ public normal_behavior
        //@   ensures this.l == l;
        //@ pure
        public Link3(Link2 l) { this.l = l; }
        //@ public normal_behavior
        //@   assignable g;
        public void change() { l.l.c.state = 1; }
    }
    //@ assignable \nothing;
    static void newLinkedBad(Cell c) { new Link3(new Link2(new Link1(c))).change(); } // ERROR
    //@ assignable c.objectState;
    static void newLinked(Cell c) { new Link3(new Link2(new Link1(c))).change(); }
    //@ assignable \nothing;
    static void newLinkedNew() { new Link3(new Link2(new Link1(new Cell()))).change(); }

    static void reader(InputStream s) throws IOException {
        InputStreamReader r = new InputStreamReader(s);
        //@ ghost \bigint old = s.readPosition;
        r.read();
        //@ check s.readPosition == old; // ERROR
    }
    static void filter(InputStream s) throws IOException {
        FilterInputStream f = new BufferedInputStream(s);
        //@ ghost \bigint old = s.readPosition;
        f.read();
        //@ check s.readPosition == old; // ERROR
    }
}
