import java.util.Random;

public class TestRandom {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        sameSeed();
        wrong_sameSeed();
        reseed();
        wrong_reseed();
        bounded();
        wrong_bounded();
        badBound();
        System.out.println("DONE");
    }

    public static void sameSeed() {
        Random a = new Random(42);
        Random b = new Random(42);
        int x = a.nextInt();
        int y = b.nextInt();
        //@ check x == y;
        boolean p = a.nextBoolean();
        boolean q = b.nextBoolean();
        //@ check p == q;
    }

    public static void reseed() {
        Random a = new Random(7);
        int x = a.nextInt();
        a.setSeed(7);
        int y = a.nextInt();
        //@ check x == y;
    }

    public static void bounded() {
        Random a = new Random();
        int x = a.nextInt(10);
        //@ check 0 <= x < 10;
        double d = a.nextDouble();
        //@ check 0 <= d < 1.0;
    }

    public static void badBound() {
        Random a = new Random();
        try {
            a.nextInt(0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void wrong_sameSeed() {
        Random a = new Random(42);
        Random b = new Random(42);
        int x = a.nextInt();
        int y = b.nextInt();
        //@ check x != y;
        boolean p = a.nextBoolean();
        boolean q = b.nextBoolean();
        //@ check p != q;
    }

    public static void wrong_reseed() {
        Random a = new Random(7);
        int x = a.nextInt();
        a.setSeed(7);
        int y = a.nextInt();
        //@ check x != y;
    }

    public static void wrong_bounded() {
        Random a = new Random();
        int x = a.nextInt(10);
        //@ check !(0 <= x < 10);
        double d = a.nextDouble();
        //@ check !(0 <= d < 1.0);
    }
}
