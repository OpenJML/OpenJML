// A switch expression as an operand of && or || is translated with its attribution intact (#1398)
public class TestJava {
    enum E { A, B }
    record R(int x) {}

    public void jmlOr(int i) {
        //@ check (switch (i) { case 1 -> true; default -> false; }) || true;
        //@ check (switch (i) { case 1 -> true; default -> false; }) || i == 2;  // ERROR
    }

    public void jmlAnd(int i) {
        //@ check (switch (i) { case 1 -> true; default -> true; }) && i == i;
        //@ check (switch (i) { case 1 -> true; default -> false; }) && true; // ERROR
    }

    public void javaOr(int i) {
        boolean b = (switch (i) { case 1 -> true; default -> false; }) || i == 2;
        //@ check b == (i == 1 || i == 2);
    }

    // case 1 falls through to case 2
    public void fallThrough(int i) {
        int k = 0;
        boolean b = (switch (i) { case 1: k = 5; case 2: yield k > 0; default: yield false; }) || false;
        //@ check b == (i == 1);
    }

    public int f;

    // case 1 falls through to case 2 in a heap made since the switch began (#1384)
    //@ requires f == 0;
    public void fallThroughHeap(int i) {
        boolean b = (switch (i) { case 1: f = 5; case 2: yield f > 0; default: yield false; }) || false;
        //@ check b == (i == 1);
    }

    // exhaustive without a default
    //@ requires e != null;
    public void enumOr(E e) {
        boolean b = (switch (e) { case A -> true; case B -> false; }) || false;
        //@ check b == (e == E.A);
    }

    public void patternOr(Object o) {
        boolean b = (switch (o) { case String s -> s.isEmpty(); default -> false; }) || false;
        //@ check b == (o instanceof String s && s.isEmpty());
    }

    public void guardOr(Object o) {
        boolean b = (switch (o) { case Integer n when n > 0 -> true; default -> false; }) || false;
        //@ check b == (o instanceof Integer n && n > 0);
    }

    public void recordOr(Object o) {
        boolean b = (switch (o) { case R(int x) -> x == 1; default -> false; }) || false;
        //@ check b == (o instanceof R r && r.x() == 1);
    }
}
