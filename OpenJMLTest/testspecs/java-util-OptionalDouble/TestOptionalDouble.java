import java.util.NoSuchElementException;
import java.util.OptionalDouble;

public class TestOptionalDouble {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        present();
        empty();
        emptyThrows();
        equality();
        System.out.println("DONE");
    }

    public static void present() {
        OptionalDouble o = OptionalDouble.of(1.5);
        //@ assert o.isPresent();
        //@ assert !o.isEmpty();
        double v = o.getAsDouble();
        //@ assert v == 1.5;
        //@ assert o.orElse(2.5) == 1.5;
        //@ assert o.orElseThrow() == 1.5;
    }

    public static void empty() {
        OptionalDouble o = OptionalDouble.empty();
        //@ assert !o.isPresent();
        //@ assert o.isEmpty();
        //@ assert o.orElse(2.5) == 2.5;
        int h = o.hashCode();
        //@ assert h == 0;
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
        //@ assert ab;
        boolean ac = a.equals(c);
        //@ assert !ac;
        boolean ae = a.equals(e);
        //@ assert !ae;
        boolean as = a.equals("x");
        //@ assert !as;
    }
}
