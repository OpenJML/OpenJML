import java.lang.*;
import java.util.*;
import java.lang.invoke.*;

public class TestLongUnsigned {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        text(7L);
        parse();
        badRange("12");
        badUnsignedRange("12");
        nullUnsigned(null);
        bits(7L);
        constants(7L);
        divide(7L, 2L);
        divideLarge(7L);
        divideZero(7L);
        remainderZero(7L);
        System.out.println("DONE");
    }

    public static void text(long i) {
        //@ assume i >= 0;
        String s = Long.toUnsignedString(i);
        int n = s.length();
        String r = Long.toUnsignedString(i, 16);
        //@ check n >= 1;
        //-RAC@ check Long.parseable(s, 10);
    }

    public static void parse() {
        try {
            long a = Long.parseUnsignedLong("12");
            long b = Long.parseUnsignedLong("ff", 16);
            long c = Long.parseLong("a12b", 1, 3, 10);
            long d = Long.parseUnsignedLong("a12b", 1, 3, 10);
            boolean x = a == a;
            //@ check x;
        } catch (NumberFormatException e) {
        }
    }

    public static void badRange(String s) {
        //@ assume s.length() < 100;
        try {
            Long.parseLong(s, 1, s.length() + 1, 10);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        } catch (NumberFormatException e) {
        }
    }

    public static void badUnsignedRange(String s) {
        //@ assume s.length() < 100;
        try {
            Long.parseUnsignedLong(s, -1, 1, 10);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        } catch (NumberFormatException e) {
        }
    }

    public static void nullUnsigned(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            Long.parseUnsignedLong(s);
            //@ unreachable;
        } catch (NumberFormatException e) {
        }
    }

    public static void bits(long i) {
        long a = Long.compress(i, 0);
        long b = Long.expand(i, -1);
        long d = Long.compress(0, i);
        //@ check a == 0 && b == i && d == 0;
    }

    public static void constants(Long i) {
        boolean p = i.describeConstable().isPresent();
        Long r = i.resolveConstantDesc(MethodHandles.lookup());
        //@ check p && r == i;
    }

    public static void divide(long a, long b) {
        //@ assume a >= 0 && b > 0;
        long q = Long.divideUnsigned(a, b);
        long r = Long.remainderUnsigned(a, b);
        //@ check q == a / b && r == a % b;
    }

    public static void divideLarge(long a) {
        //@ assume a >= 0;
        long q = Long.divideUnsigned(a, -1L);
        long r = Long.remainderUnsigned(a, -1L);
        int k = Long.compareUnsigned(a, -1L);
        //@ check k < 0 ==> q == 0 && r == a;
    }

    public static void divideZero(long a) {
        try {
            Long.divideUnsigned(a, 0L);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    public static void remainderZero(long a) {
        try {
            Long.remainderUnsigned(a, 0L);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }
}
