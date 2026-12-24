import java.util.NoSuchElementException;
import java.util.OptionalLong;

public class TestOptionalLong {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        present();
        wrong_present();
        empty();
        wrong_empty();
        emptyThrows();
        equality();
        wrong_equality();
        hash();
        wrong_hash();
        System.out.println("DONE");
    }

    public static void present() {
        OptionalLong o = OptionalLong.of(42L);
        //@ check o.isPresent();
        //@ check !o.isEmpty();
        long v = o.getAsLong();
        //@ check v == 42L;
        //@ check o.orElse(7L) == 42L;
        //@ check o.orElseThrow() == 42L;
    }

    public static void empty() {
        OptionalLong o = OptionalLong.empty();
        //@ check !o.isPresent();
        //@ check o.isEmpty();
        //@ check o.orElse(7L) == 7L;
        int h = o.hashCode();
        //@ check h == 0;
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
        //@ check ab;
        boolean ac = a.equals(c);
        //@ check !ac;
        boolean ae = a.equals(e);
        //@ check !ae;
        boolean as = a.equals("x");
        //@ check !as;
    }

    public static void wrong_present() {
        OptionalLong o = OptionalLong.of(42L);
        //@ check !o.isPresent();
        //@ check o.isEmpty();
        long v = o.getAsLong();
        //@ check v != 42L;
        //@ check o.orElse(7L) != 42L;
        //@ check o.orElseThrow() != 42L;
    }

    public static void wrong_empty() {
        OptionalLong o = OptionalLong.empty();
        //@ check o.isPresent();
        //@ check !o.isEmpty();
        //@ check o.orElse(7L) != 7L;
        int h = o.hashCode();
        //@ check h != 0;
    }

    public static void wrong_equality() {
        OptionalLong a = OptionalLong.of(42L);
        OptionalLong b = OptionalLong.of(42L);
        OptionalLong c = OptionalLong.of(7L);
        OptionalLong e = OptionalLong.empty();
        boolean ab = a.equals(b);
        //@ check !ab;
        boolean ac = a.equals(c);
        //@ check ac;
        boolean ae = a.equals(e);
        //@ check ae;
        boolean as = a.equals("x");
        //@ check as;
    }

    // hashCode is Long.hashCode of the value: the two 32-bit halves xor-ed (#1225)
    public static void hash() {
        int h = OptionalLong.of(42L).hashCode();
        //@ check h == 42;
        int hh = OptionalLong.of(1L << 32).hashCode();
        //@ check hh == 1;
        int hn = OptionalLong.of(-1L).hashCode();
        //@ check hn == 0;
    }

    public static void wrong_hash() {
        int h = OptionalLong.of(42L).hashCode();
        //@ check h != 42;
        int hh = OptionalLong.of(1L << 32).hashCode();
        //@ check hh != 1;
        int hn = OptionalLong.of(-1L).hashCode();
        //@ check hn != 0;
    }
}
