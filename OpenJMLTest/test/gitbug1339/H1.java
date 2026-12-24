// A lambda initializing a non-null field is emitted once, so the class loads (#1339)
public class H1 {
    static Runnable R = () -> System.out.println("static field");
    Runnable r = () -> System.out.println("instance field");
    public static void main(String... args) {
        R.run();
        new H1().r.run();
    }
}
