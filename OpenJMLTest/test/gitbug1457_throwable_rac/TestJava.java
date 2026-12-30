// Throwable.toString's general case is normal_behavior, under RAC too: an override may not throw (#1457)
public class TestJava {
    public static class Unspecified extends RuntimeException {
        public String toString() { return "Unspecified"; }
    }

    public static class Throws extends RuntimeException {
        public String toString() { throw new IllegalStateException(); } // ERROR
    }

    public static void test(Throwable t) {
        try {
            System.out.println(t.toString());
        } catch (IllegalStateException e) {
            System.out.println("exception");
        }
    }

    public static void main(String... args) {
        test(new RuntimeException("message"));
        test(new Unspecified());
        System.out.println("NOW THROWS");
        test(new Throws());
        System.out.println("END");
    }
}
