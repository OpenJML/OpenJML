import java.util.NoSuchElementException;
import java.util.OptionalInt;

public class TestOptionalInt {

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

    public static void wrong_present() {
        OptionalInt o = OptionalInt.of(42);
        //@ check !o.isPresent();
        //@ check o.isEmpty();
        int v = o.getAsInt();
        //@ check v != 42;
        //@ check o.orElse(7) != 42;
        //@ check o.orElseThrow() != 42;
    }

    public static void wrong_empty() {
        OptionalInt o = OptionalInt.empty();
        //@ check o.isPresent();
        //@ check !o.isEmpty();
        //@ check o.orElse(7) != 7;
        int h = o.hashCode();
        //@ check h != 0;
    }

    public static void wrong_equality() {
        OptionalInt a = OptionalInt.of(42);
        OptionalInt b = OptionalInt.of(42);
        OptionalInt c = OptionalInt.of(7);
        OptionalInt e = OptionalInt.empty();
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
