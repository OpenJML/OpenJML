// --defaults=constructor:pure makes constructors pure, but leaves ordinary methods assignable \everything (#1404)
public class TestJava {
    public int f;
    public static int s;

    public TestJava() {
        f = 1;
    }

    public TestJava(int x) {
        s = x; // ERROR: not a field of the new object
    }

    public void method() {
        f = 2;
    }
}
