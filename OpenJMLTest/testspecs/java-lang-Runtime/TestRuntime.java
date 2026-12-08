@org.jmlspecs.annotation.NullableByDefault
public class TestRuntime {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc();
    }

    public static void esc() {
        Runtime r = Runtime.getRuntime();
        Runtime r2 = Runtime.getRuntime();
        //@ check r == r2;
        Runtime.Version v = Runtime.version();
        //@ check v != null;
    }
}
