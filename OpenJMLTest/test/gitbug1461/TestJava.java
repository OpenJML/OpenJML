// A call of a pure StrictMath method without parameters was an internal error. specs/ declares random pure for this test
public class TestJava {
    public static void inCode() {
        double d = StrictMath.random();
        //@ assert 0.0 <= d < 1.0;
    }

    public static void bad() {
        double d = StrictMath.random();
        //@ assert d < 0.5; // ERROR
    }
}
