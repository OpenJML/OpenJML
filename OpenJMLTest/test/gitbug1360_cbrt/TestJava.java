// #1360: the spec of Math.cbrt had no case for negative values or for values above 1.0E300
public class TestJava {
    static void negative() {
        double d = Math.cbrt(-8.0);
        //@ check d < 0.0;
    }

    static void large() {
        double d = Math.cbrt(1.0E305);
        //@ check d > 0.0 && Double.isFinite(d);
    }

    static void largeNegative() {
        double d = Math.cbrt(-1.0E305);
        //@ check d < 0.0 && Double.isFinite(d);
    }

    static void wrong_negative() {
        double d = Math.cbrt(-8.0);
        //@ check d > 0.0;
    }

    static void wrong_large() {
        double d = Math.cbrt(1.0E305);
        //@ check d < 0.0;
    }

    static void wrong_largeNegative() {
        double d = Math.cbrt(-1.0E305);
        //@ check d > 0.0;
    }
}
