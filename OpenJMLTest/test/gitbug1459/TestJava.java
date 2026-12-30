// Local and anonymous classes with field initializers and initializer blocks compile and run (#1459)
public class TestJava {
    void inInstanceMethod() {
        System.out.println(new Object() { int z = 7; public String toString() { return "instance method " + z; } });
    }

    public static void main(String... args) {
        System.out.println(new Object() { int z = 7; public String toString() { return "literal " + z; } });
        System.out.println(new Object() { int z = args.length; public String toString() { return "captured " + z; } });
        System.out.println(new Object() { int z; { z = 7; } public String toString() { return "block " + z; } });
        class L { int z = 7; }
        System.out.println("local class " + new L().z);
        System.out.println(new Object() {
            Object q = new Object() { int w = 9; public String toString() { return "nested " + w; } };
            int k = 1;
            public String toString() { return q + " " + k; }
        });
        Runnable r = () -> {
            Object p = new Object() { int z = 3; public String toString() { return "lambda " + z; } };
            System.out.println(p);
        };
        r.run();
        new TestJava().inInstanceMethod();
        System.out.println("END");
    }
}
