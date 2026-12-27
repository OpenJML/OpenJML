// RAC: Object.hashCode's identityHashCode case is not checked for a class that overrides hashCode (#1263)
public class TestJava {
    static class P {
        @Override public int hashCode() { return 42; }
    }

    public static void main(String... args) {
        Object o = new P();
        System.out.println(o.hashCode()); // no report
        o = new Object();
        System.out.println(o.hashCode() == System.identityHashCode(o)); // no report
        System.out.println("END");
    }
}
