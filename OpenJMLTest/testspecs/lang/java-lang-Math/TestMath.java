public class TestMath {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        exact();
        wrong_exact();
        exactOverflow();
        floor();
        wrong_floor();
        floorNegative();
        wrong_floorNegative();
        System.out.println("DONE");
    }

    public static void exact() {
        //@ check Math.addExact(2, 3) == 5;
        //@ check Math.subtractExact(2L, 3L) == -1;
        //@ check Math.multiplyExact(-4L, 5) == -20;
        //@ check Math.multiplyExact(6, 7) == 42;
        //@ check Math.incrementExact(Integer.MAX_VALUE - 1) == Integer.MAX_VALUE;
        //@ check Math.negateExact(-5L) == 5;
        //@ check Math.toIntExact(-7L) == -7;
    }

    public static void exactOverflow() {
        try {
            Math.addExact(Long.MAX_VALUE, 1L);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            Math.multiplyExact(1L << 40, 1L << 30);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            Math.negateExact(Integer.MIN_VALUE);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            Math.toIntExact(1L << 31);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    public static void floor() {
        //@ check Math.floorDiv(7, 2) == 3;
        //@ check Math.floorMod(7, 2) == 1;
        //@ check Math.floorDiv(Long.MIN_VALUE, -1L) == Long.MIN_VALUE;
        //@ check Math.floorMod(10L, 5L) == 0;
    }

    public static void floorNegative() {
        //@ check Math.floorDiv(-7, 2) == -4;
        //@ check Math.floorMod(-7, 2) == 1;
        //@ check Math.floorDiv(7L, -2) == -4;
        //@ check Math.floorMod(7L, -2) == -1;
        //@ check Math.floorMod(-1_500_000_000L, 1_000_000_000L) == 500_000_000L;
        try {
            Math.floorMod(3, 0);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    public static void wrong_exact() {
        //@ check !(Math.addExact(2, 3) == 5);
        //@ check !(Math.subtractExact(2L, 3L) == -1);
        //@ check !(Math.multiplyExact(-4L, 5) == -20);
        //@ check !(Math.multiplyExact(6, 7) == 42);
        //@ check !(Math.incrementExact(Integer.MAX_VALUE - 1) == Integer.MAX_VALUE);
        //@ check !(Math.negateExact(-5L) == 5);
        //@ check !(Math.toIntExact(-7L) == -7);
    }

    public static void wrong_floor() {
        //@ check !(Math.floorDiv(7, 2) == 3);
        //@ check !(Math.floorMod(7, 2) == 1);
        //@ check !(Math.floorDiv(Long.MIN_VALUE, -1L) == Long.MIN_VALUE);
        //@ check !(Math.floorMod(10L, 5L) == 0);
    }

    public static void wrong_floorNegative() {
        //@ check !(Math.floorDiv(-7, 2) == -4);
        //@ check !(Math.floorMod(-7, 2) == 1);
        //@ check !(Math.floorDiv(7L, -2) == -4);
        //@ check !(Math.floorMod(7L, -2) == -1);
        //@ check !(Math.floorMod(-1_500_000_000L, 1_000_000_000L) == 500_000_000L);
        try {
            Math.floorMod(3, 0);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }
}
