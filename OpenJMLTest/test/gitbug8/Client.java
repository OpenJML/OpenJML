public class Client {
    //-RAC@ ensures \result == a.isEqualTo(b);
    public static boolean eq(Point a, /*@ nullable */ Object b) { return a.equals(b); }

    public static void values() {
        Point p = new Point(1,2);
        Point q = new Point(1,2);
        boolean r = p.equals(q);
        //@ check r;
        //-RAC@ check p.isEqualTo(q);   // still known after equals assigned privateState
        //-RAC@ check !p.isEqualTo(null);
        //-RAC@ check p.isEqualTo(p);
    }

    public static void exactObject() {
        Object o = new Object();
        Object oo = new Object();
        boolean r = o.equals(oo);
        //@ check !r;
    }

    public static void partial(Partial a, Partial b) {
        boolean r = a.equals(b);
        //-RAC@ check r == a.isEqualTo(b);
        a.setW(3);                       // outside equalityState: the value is kept
        //-RAC@ check r == a.isEqualTo(b);
        a.k = 5;                         // inside equalityState: the value is lost
        //-RAC@ check r == a.isEqualTo(b); // ERROR
    }

    //@ pure
    public static boolean pureCaller(Point a, Point b) {
        return a.equals(b);              // ERROR: equals may assign privateState
    }
}
