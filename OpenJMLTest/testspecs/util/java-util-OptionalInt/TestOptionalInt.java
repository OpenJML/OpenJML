import java.util.NoSuchElementException;
import java.util.OptionalInt;

public class TestOptionalInt {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        present();
        wrong_present_1();
        wrong_present_2();
        wrong_present_3();
        wrong_present_4();
        wrong_present_5();
        empty();
        wrong_empty_1();
        wrong_empty_2();
        wrong_empty_3();
        wrong_empty_4();
        emptyThrows();
        equality();
        wrong_equality_1();
        wrong_equality_2();
        wrong_equality_3();
        wrong_equality_4();
        System.out.println("DONE");
    }

    public static void present() {
        OptionalInt o = OptionalInt.of(42);
        //@ check o.isPresent();
        //@ check !o.isEmpty();
        int v = o.getAsInt();
        //@ check v == 42;
        //@ check o.orElse(7) == 42;
        //@ check o.orElseThrow() == 42;
    }

    public static void empty() {
        OptionalInt o = OptionalInt.empty();
        //@ check !o.isPresent();
        //@ check o.isEmpty();
        //@ check o.orElse(7) == 7;
        int h = o.hashCode();
        //@ check h == 0;
    }

    public static void emptyThrows() {
        OptionalInt o = OptionalInt.empty();
        try {
            o.getAsInt();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
        try {
            o.orElseThrow();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void equality() {
        OptionalInt a = OptionalInt.of(42);
        OptionalInt b = OptionalInt.of(42);
        OptionalInt c = OptionalInt.of(7);
        OptionalInt e = OptionalInt.empty();
        boolean ab = a.equals(b);
        //@ check ab;
        boolean ac = a.equals(c);
        //@ check !ac;
        boolean ae = a.equals(e);
        //@ check !ae;
        boolean as = a.equals("x");
        //@ check !as;
    }

    public static void wrong_present_1() {
        OptionalInt o = OptionalInt.of(42);
        //@ check !o.isPresent();
    }

    public static void wrong_present_2() {
        OptionalInt o = OptionalInt.of(42);
        //@ check o.isEmpty();
    }

    public static void wrong_present_3() {
        OptionalInt o = OptionalInt.of(42);
        int v = o.getAsInt();
        //@ check v != 42;
    }

    public static void wrong_present_4() {
        OptionalInt o = OptionalInt.of(42);
        int v = o.getAsInt();
        //@ check o.orElse(7) != 42;
    }

    public static void wrong_present_5() {
        OptionalInt o = OptionalInt.of(42);
        int v = o.getAsInt();
        //@ check o.orElseThrow() != 42;
    }

    public static void wrong_empty_1() {
        OptionalInt o = OptionalInt.empty();
        //@ check o.isPresent();
    }

    public static void wrong_empty_2() {
        OptionalInt o = OptionalInt.empty();
        //@ check !o.isEmpty();
    }

    public static void wrong_empty_3() {
        OptionalInt o = OptionalInt.empty();
        //@ check o.orElse(7) != 7;
    }

    public static void wrong_empty_4() {
        OptionalInt o = OptionalInt.empty();
        int h = o.hashCode();
        //@ check h != 0;
    }

    public static void wrong_equality_1() {
        OptionalInt a = OptionalInt.of(42);
        OptionalInt b = OptionalInt.of(42);
        OptionalInt c = OptionalInt.of(7);
        OptionalInt e = OptionalInt.empty();
        boolean ab = a.equals(b);
        //@ check !ab;
    }

    public static void wrong_equality_2() {
        OptionalInt a = OptionalInt.of(42);
        OptionalInt b = OptionalInt.of(42);
        OptionalInt c = OptionalInt.of(7);
        OptionalInt e = OptionalInt.empty();
        boolean ab = a.equals(b);
        boolean ac = a.equals(c);
        //@ check ac;
    }

    public static void wrong_equality_3() {
        OptionalInt a = OptionalInt.of(42);
        OptionalInt b = OptionalInt.of(42);
        OptionalInt c = OptionalInt.of(7);
        OptionalInt e = OptionalInt.empty();
        boolean ab = a.equals(b);
        boolean ac = a.equals(c);
        boolean ae = a.equals(e);
        //@ check ae;
    }

    public static void wrong_equality_4() {
        OptionalInt a = OptionalInt.of(42);
        OptionalInt b = OptionalInt.of(42);
        OptionalInt c = OptionalInt.of(7);
        OptionalInt e = OptionalInt.empty();
        boolean ab = a.equals(b);
        boolean ac = a.equals(c);
        boolean ae = a.equals(e);
        boolean as = a.equals("x");
        //@ check as;
    }
}
