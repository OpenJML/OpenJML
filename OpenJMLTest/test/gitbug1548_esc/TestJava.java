// ESC: the values of Boolean.TRUE and Boolean.FALSE, by booleanValue() and by theBoolean
public class TestJava {
    static void values() {
        //@ check Boolean.TRUE.booleanValue() & !Boolean.FALSE.booleanValue();
        //@ check Boolean.TRUE.theBoolean & !Boolean.FALSE.theBoolean;
    }
    static void same(Boolean b) {
        //@ check b.booleanValue() == b.theBoolean;
        boolean v = b;
        //@ check v == b.theBoolean;
    }
    static void wrong1() {
        //@ check Boolean.FALSE.booleanValue(); // ERROR
    }
    static void wrong2() {
        //@ check Boolean.FALSE.theBoolean; // ERROR
    }
}
