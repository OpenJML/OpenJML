import java.util.NoSuchElementException;
import java.util.OptionalDouble;

public class TestOptionalDouble {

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
        OptionalDouble o = OptionalDouble.of(1.5);
        //@ check o.isPresent();
        //@ check !o.isEmpty();
        double v = o.getAsDouble();
        //@ check v == 1.5;
        //@ check o.orElse(2.5) == 1.5;
        //@ check o.orElseThrow() == 1.5;
    }

    public static void empty() {
        OptionalDouble o = OptionalDouble.empty();
        //@ check !o.isPresent();
        //@ check o.isEmpty();
        //@ check o.orElse(2.5) == 2.5;
        int h = o.hashCode();
        //@ check h == 0;
    }

    public static void emptyThrows() {
        OptionalDouble o = OptionalDouble.empty();
        try {
            o.getAsDouble();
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
        OptionalDouble a = OptionalDouble.of(1.5);
        OptionalDouble b = OptionalDouble.of(1.5);
        OptionalDouble c = OptionalDouble.of(2.5);
        OptionalDouble e = OptionalDouble.empty();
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
        OptionalDouble o = OptionalDouble.of(1.5);
        //@ check !o.isPresent();
    }

    public static void wrong_present_2() {
        OptionalDouble o = OptionalDouble.of(1.5);
        //@ check o.isEmpty();
    }

    public static void wrong_present_3() {
        OptionalDouble o = OptionalDouble.of(1.5);
        double v = o.getAsDouble();
        //@ check v != 1.5;
    }

    public static void wrong_present_4() {
        OptionalDouble o = OptionalDouble.of(1.5);
        double v = o.getAsDouble();
        //@ check o.orElse(2.5) != 1.5;
    }

    public static void wrong_present_5() {
        OptionalDouble o = OptionalDouble.of(1.5);
        double v = o.getAsDouble();
        //@ check o.orElseThrow() != 1.5;
    }

    public static void wrong_empty_1() {
        OptionalDouble o = OptionalDouble.empty();
        //@ check o.isPresent();
    }

    public static void wrong_empty_2() {
        OptionalDouble o = OptionalDouble.empty();
        //@ check !o.isEmpty();
    }

    public static void wrong_empty_3() {
        OptionalDouble o = OptionalDouble.empty();
        //@ check o.orElse(2.5) != 2.5;
    }

    public static void wrong_empty_4() {
        OptionalDouble o = OptionalDouble.empty();
        int h = o.hashCode();
        //@ check h != 0;
    }

    public static void wrong_equality_1() {
        OptionalDouble a = OptionalDouble.of(1.5);
        OptionalDouble b = OptionalDouble.of(1.5);
        OptionalDouble c = OptionalDouble.of(2.5);
        OptionalDouble e = OptionalDouble.empty();
        boolean ab = a.equals(b);
        //@ check !ab;
    }

    public static void wrong_equality_2() {
        OptionalDouble a = OptionalDouble.of(1.5);
        OptionalDouble b = OptionalDouble.of(1.5);
        OptionalDouble c = OptionalDouble.of(2.5);
        OptionalDouble e = OptionalDouble.empty();
        boolean ab = a.equals(b);
        boolean ac = a.equals(c);
        //@ check ac;
    }

    public static void wrong_equality_3() {
        OptionalDouble a = OptionalDouble.of(1.5);
        OptionalDouble b = OptionalDouble.of(1.5);
        OptionalDouble c = OptionalDouble.of(2.5);
        OptionalDouble e = OptionalDouble.empty();
        boolean ab = a.equals(b);
        boolean ac = a.equals(c);
        boolean ae = a.equals(e);
        //@ check ae;
    }

    public static void wrong_equality_4() {
        OptionalDouble a = OptionalDouble.of(1.5);
        OptionalDouble b = OptionalDouble.of(1.5);
        OptionalDouble c = OptionalDouble.of(2.5);
        OptionalDouble e = OptionalDouble.empty();
        boolean ab = a.equals(b);
        boolean ac = a.equals(c);
        boolean ae = a.equals(e);
        boolean as = a.equals("x");
        //@ check as;
    }
}
