import java.util.UUID;

public class TestUUID {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        bits();
        wrong_bits_1();
        wrong_bits_2();
        wrong_bits_3();
        wrong_bits_4();
        wrong_bits_5();
        wrong_bits_6();
        timeBased();
        wrong_timeBased_1();
        wrong_timeBased_2();
        wrong_timeBased_3();
        wrong_timeBased_4();
        notTimeBased();
        wrong_notTimeBased();
        compare();
        wrong_compare_1();
        wrong_compare_2();
        wrong_compare_3();
        wrong_compare_4();
        wrong_compare_5();
        random();
        wrong_random_1();
        wrong_random_2();
        wrong_random_3();
        System.out.println("DONE");
    }

    public static void bits() {
        UUID u = new UUID(0x123456789abcdef0L, 0x0fedcba987654321L);
        //@ check u.getMostSignificantBits() == 0x123456789abcdef0L;
        //@ check u.getLeastSignificantBits() == 0x0fedcba987654321L;
        //@ check u.version() == 0x0d;
        //@ check u.variant() == 0;
        UUID v = new UUID(0x123456789abcdef0L, 0x0fedcba987654321L);
        boolean b = u.equals(v);
        //@ check b;
        //@ check u.hashCode() == v.hashCode();
    }

    public static void timeBased() {
        UUID u = new UUID(0x0000000000001000L, 0x8000000000000005L);
        //@ check u.version() == 1;
        //@ check u.variant() == 2;
        long n = u.node();
        //@ check n == 5;
        int c = u.clockSequence();
        //@ check c == 0;
    }

    public static void notTimeBased() {
        UUID u = new UUID(0x0000000000004000L, 0x8000000000000005L);
        //@ check u.version() == 4;
        try {
            u.timestamp();
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void compare() {
        UUID a = new UUID(1, 2);
        UUID b = new UUID(1, 3);
        UUID c = new UUID(-1, 0);
        //@ check a.compareTo(b) < 0;
        //@ check b.compareTo(a) > 0;
        //@ check a.compareTo(a) == 0;
        //@ check c.compareTo(a) < 0;
        boolean e = a.equals(b);
        //@ check !e;
    }

    public static void random() {
        UUID r = UUID.randomUUID();
        //@ check r.version() == 4;
        //@ check r.variant() == 2;
        String s = r.toString();
        //@ check s.length() == 36;
    }

    public static void wrong_bits_1() {
        UUID u = new UUID(0x123456789abcdef0L, 0x0fedcba987654321L);
        //@ check u.getMostSignificantBits() != 0x123456789abcdef0L;
    }

    public static void wrong_bits_2() {
        UUID u = new UUID(0x123456789abcdef0L, 0x0fedcba987654321L);
        //@ check u.getLeastSignificantBits() != 0x0fedcba987654321L;
    }

    public static void wrong_bits_3() {
        UUID u = new UUID(0x123456789abcdef0L, 0x0fedcba987654321L);
        //@ check u.version() != 0x0d;
    }

    public static void wrong_bits_4() {
        UUID u = new UUID(0x123456789abcdef0L, 0x0fedcba987654321L);
        //@ check u.variant() != 0;
    }

    public static void wrong_bits_5() {
        UUID u = new UUID(0x123456789abcdef0L, 0x0fedcba987654321L);
        UUID v = new UUID(0x123456789abcdef0L, 0x0fedcba987654321L);
        boolean b = u.equals(v);
        //@ check !b;
    }

    public static void wrong_bits_6() {
        UUID u = new UUID(0x123456789abcdef0L, 0x0fedcba987654321L);
        UUID v = new UUID(0x123456789abcdef0L, 0x0fedcba987654321L);
        boolean b = u.equals(v);
        //@ check u.hashCode() != v.hashCode();
    }

    public static void wrong_timeBased_1() {
        UUID u = new UUID(0x0000000000001000L, 0x8000000000000005L);
        //@ check u.version() != 1;
    }

    public static void wrong_timeBased_2() {
        UUID u = new UUID(0x0000000000001000L, 0x8000000000000005L);
        //@ check u.variant() != 2;
    }

    public static void wrong_timeBased_3() {
        UUID u = new UUID(0x0000000000001000L, 0x8000000000000005L);
        long n = u.node();
        //@ check n != 5;
    }

    public static void wrong_timeBased_4() {
        UUID u = new UUID(0x0000000000001000L, 0x8000000000000005L);
        long n = u.node();
        int c = u.clockSequence();
        //@ check c != 0;
    }

    public static void wrong_notTimeBased() {
        UUID u = new UUID(0x0000000000004000L, 0x8000000000000005L);
        //@ check u.version() != 4;
        try {
            u.timestamp();
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void wrong_compare_1() {
        UUID a = new UUID(1, 2);
        UUID b = new UUID(1, 3);
        //@ check !(a.compareTo(b) < 0);
    }

    public static void wrong_compare_2() {
        UUID a = new UUID(1, 2);
        UUID b = new UUID(1, 3);
        //@ check !(b.compareTo(a) > 0);
    }

    public static void wrong_compare_3() {
        UUID a = new UUID(1, 2);
        //@ check a.compareTo(a) != 0;
    }

    public static void wrong_compare_4() {
        UUID a = new UUID(1, 2);
        UUID c = new UUID(-1, 0);
        //@ check !(c.compareTo(a) < 0);
    }

    public static void wrong_compare_5() {
        UUID a = new UUID(1, 2);
        UUID b = new UUID(1, 3);
        boolean e = a.equals(b);
        //@ check e;
    }

    public static void wrong_random_1() {
        UUID r = UUID.randomUUID();
        //@ check r.version() != 4;
    }

    public static void wrong_random_2() {
        UUID r = UUID.randomUUID();
        //@ check r.variant() != 2;
    }

    public static void wrong_random_3() {
        UUID r = UUID.randomUUID();
        String s = r.toString();
        //@ check s.length() != 36;
    }
}
