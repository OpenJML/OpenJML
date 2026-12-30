// Object.toString's general case is behavior, under RAC too: an override may throw, unless its own spec says not (#1457)
public class TestJava {
    public interface I { }

    public static class Inherits implements I { }

    public static class Throws implements I {
        public String toString() { throw new IllegalStateException(); }
    }

    public static class Wrong implements I {
        //@ also public normal_behavior
        public String toString() { throw new IllegalStateException(); } // ERROR
    }

    public static void test(I i) {
        try {
            System.out.println(i.toString().length() > 0);
        } catch (IllegalStateException e) {
            System.out.println("exception");
        }
    }

    public static void main(String... args) {
        System.out.println(new Object().toString().length() > 0);
        test(new Inherits());
        test(new Throws());
        System.out.println("NOW WRONG");
        test(new Wrong());
        System.out.println("END");
    }
}
