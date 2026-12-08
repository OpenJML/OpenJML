import java.util.NoSuchElementException;
import java.util.OptionalLong;

public class TestOptionalLong {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        present();
        empty();
        emptyThrows();
        equality();
        System.out.println("DONE");
    }

    public static void present() {
        OptionalLong o = OptionalLong.of(42L);
        //@ assert o.isPresent();
        //@ assert !o.isEmpty();
        long v = o.getAsLong();
        //@ assert v == 42L;
        //@ assert o.orElse(7L) == 42L;
        //@ assert o.orElseThrow() == 42L;
    }

    public static void empty() {
        OptionalLong o = OptionalLong.empty();
        //@ assert !o.isPresent();
        //@ assert o.isEmpty();
        //@ assert o.orElse(7L) == 7L;
        int h = o.hashCode();
        //@ assert h == 0;
    }

    public static void emptyThrows() {
        OptionalLong o = OptionalLong.empty();
        try {
            o.getAsLong();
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
        OptionalLong a = OptionalLong.of(42L);
        OptionalLong b = OptionalLong.of(42L);
        OptionalLong c = OptionalLong.of(7L);
        OptionalLong e = OptionalLong.empty();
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
