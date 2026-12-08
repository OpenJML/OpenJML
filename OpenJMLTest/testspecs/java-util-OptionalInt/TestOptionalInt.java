import java.util.NoSuchElementException;
import java.util.OptionalInt;

public class TestOptionalInt {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        present();
        empty();
        emptyThrows();
        equality();
        System.out.println("DONE");
    }

    public static void present() {
        OptionalInt o = OptionalInt.of(42);
        //@ assert o.isPresent();
        //@ assert !o.isEmpty();
        int v = o.getAsInt();
        //@ assert v == 42;
        //@ assert o.orElse(7) == 42;
        //@ assert o.orElseThrow() == 42;
    }

    public static void empty() {
        OptionalInt o = OptionalInt.empty();
        //@ assert !o.isPresent();
        //@ assert o.isEmpty();
        //@ assert o.orElse(7) == 7;
        int h = o.hashCode();
        //@ assert h == 0;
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
        //@ assert ab;
        boolean ac = a.equals(c);
        //@ assert !ac;
        boolean ae = a.equals(e);
        //@ assert !ae;
        boolean as = a.equals("x");
        //@ assert !as;
    }
}
