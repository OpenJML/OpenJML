@org.jmlspecs.annotation.NullableByDefault
public class TestRuntime {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc();
        wrong_esc_1();
        wrong_esc_2();
    }

    public static void esc() {
        Runtime r = Runtime.getRuntime();
        Runtime r2 = Runtime.getRuntime();
        //@ check r == r2;
        Runtime.Version v = Runtime.version();
        //@ check v != null;
    }

    public static void wrong_esc_1() {
        Runtime r = Runtime.getRuntime();
        Runtime r2 = Runtime.getRuntime();
        //@ check r != r2;
    }

    public static void wrong_esc_2() {
        Runtime r = Runtime.getRuntime();
        Runtime r2 = Runtime.getRuntime();
        Runtime.Version v = Runtime.version();
        //@ check v == null;
    }
}
