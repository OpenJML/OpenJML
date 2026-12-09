import java.util.NoSuchElementException;
import java.util.OptionalDouble;

public class TestOptionalDouble {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        present();
        wrong_present();
        empty();
        wrong_empty();
        emptyThrows();
        equality();
        wrong_equality();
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

    public static void wrong_present() {
        OptionalDouble o = OptionalDouble.of(1.5);
        //@ check !o.isPresent();
        //@ check o.isEmpty();
        double v = o.getAsDouble();
        //@ check v != 1.5;
        //@ check o.orElse(2.5) != 1.5;
        //@ check o.orElseThrow() != 1.5;
    }

    public static void wrong_empty() {
        OptionalDouble o = OptionalDouble.empty();
        //@ check o.isPresent();
        //@ check !o.isEmpty();
        //@ check o.orElse(2.5) != 2.5;
        int h = o.hashCode();
        //@ check h != 0;
    }

    public static void wrong_equality() {
        OptionalDouble a = OptionalDouble.of(1.5);
        OptionalDouble b = OptionalDouble.of(1.5);
        OptionalDouble c = OptionalDouble.of(2.5);
        OptionalDouble e = OptionalDouble.empty();
        boolean ab = a.equals(b);
        //@ check !ab;
        boolean ac = a.equals(c);
        //@ check ac;
        boolean ae = a.equals(e);
        //@ check ae;
        boolean as = a.equals("x");
        //@ check as;
    }
}
