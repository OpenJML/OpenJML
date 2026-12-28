import java.util.NoSuchElementException;
import java.util.OptionalLong;

public class TestOptionalLong {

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
        hash();
        wrong_hash_1();
        wrong_hash_2();
        wrong_hash_3();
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

    public static void wrong_present_1() {
        OptionalLong o = OptionalLong.of(42L);
        //@ check !o.isPresent();
    }

    public static void wrong_present_2() {
        OptionalLong o = OptionalLong.of(42L);
        //@ check o.isEmpty();
    }

    public static void wrong_present_3() {
        OptionalLong o = OptionalLong.of(42L);
        long v = o.getAsLong();
        //@ check v != 42L;
    }

    public static void wrong_present_4() {
        OptionalLong o = OptionalLong.of(42L);
        long v = o.getAsLong();
        //@ check o.orElse(7L) != 42L;
    }

    public static void wrong_present_5() {
        OptionalLong o = OptionalLong.of(42L);
        long v = o.getAsLong();
        //@ check o.orElseThrow() != 42L;
    }

    public static void wrong_empty_1() {
        OptionalLong o = OptionalLong.empty();
        //@ check o.isPresent();
    }

    public static void wrong_empty_2() {
        OptionalLong o = OptionalLong.empty();
        //@ check !o.isEmpty();
    }

    public static void wrong_empty_3() {
        OptionalLong o = OptionalLong.empty();
        //@ check o.orElse(7L) != 7L;
    }

    public static void wrong_empty_4() {
        OptionalLong o = OptionalLong.empty();
        int h = o.hashCode();
        //@ check h != 0;
    }

    public static void wrong_equality_1() {
        OptionalLong a = OptionalLong.of(42L);
        OptionalLong b = OptionalLong.of(42L);
        OptionalLong c = OptionalLong.of(7L);
        OptionalLong e = OptionalLong.empty();
        boolean ab = a.equals(b);
        //@ check !ab;
    }

    public static void wrong_equality_2() {
        OptionalLong a = OptionalLong.of(42L);
        OptionalLong b = OptionalLong.of(42L);
        OptionalLong c = OptionalLong.of(7L);
        OptionalLong e = OptionalLong.empty();
        boolean ab = a.equals(b);
        boolean ac = a.equals(c);
        //@ check ac;
    }

    public static void wrong_equality_3() {
        OptionalLong a = OptionalLong.of(42L);
        OptionalLong b = OptionalLong.of(42L);
        OptionalLong c = OptionalLong.of(7L);
        OptionalLong e = OptionalLong.empty();
        boolean ab = a.equals(b);
        boolean ac = a.equals(c);
        boolean ae = a.equals(e);
        //@ check ae;
    }

    public static void wrong_equality_4() {
        OptionalLong a = OptionalLong.of(42L);
        OptionalLong b = OptionalLong.of(42L);
        OptionalLong c = OptionalLong.of(7L);
        OptionalLong e = OptionalLong.empty();
        boolean ab = a.equals(b);
        boolean ac = a.equals(c);
        boolean ae = a.equals(e);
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

    public static void wrong_hash_1() {
        int h = OptionalLong.of(42L).hashCode();
        //@ check h != 42;
    }

    public static void wrong_hash_2() {
        int h = OptionalLong.of(42L).hashCode();
        int hh = OptionalLong.of(1L << 32).hashCode();
        //@ check hh != 1;
    }

    public static void wrong_hash_3() {
        int h = OptionalLong.of(42L).hashCode();
        int hh = OptionalLong.of(1L << 32).hashCode();
        int hn = OptionalLong.of(-1L).hashCode();
        //@ check hn != 0;
    }
}
