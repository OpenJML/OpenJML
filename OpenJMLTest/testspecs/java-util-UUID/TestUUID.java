import java.util.UUID;

public class TestUUID {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        bits();
        wrong_bits();
        timeBased();
        wrong_timeBased();
        notTimeBased();
        wrong_notTimeBased();
        compare();
        wrong_compare();
        random();
        wrong_random();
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

    public static void wrong_bits() {
        UUID u = new UUID(0x123456789abcdef0L, 0x0fedcba987654321L);
        //@ check u.getMostSignificantBits() != 0x123456789abcdef0L;
        //@ check u.getLeastSignificantBits() != 0x0fedcba987654321L;
        //@ check u.version() != 0x0d;
        //@ check u.variant() != 0;
        UUID v = new UUID(0x123456789abcdef0L, 0x0fedcba987654321L);
        boolean b = u.equals(v);
        //@ check !b;
        //@ check u.hashCode() != v.hashCode();
    }

    public static void wrong_timeBased() {
        UUID u = new UUID(0x0000000000001000L, 0x8000000000000005L);
        //@ check u.version() != 1;
        //@ check u.variant() != 2;
        long n = u.node();
        //@ check n != 5;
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

    public static void wrong_compare() {
        UUID a = new UUID(1, 2);
        UUID b = new UUID(1, 3);
        UUID c = new UUID(-1, 0);
        //@ check !(a.compareTo(b) < 0);
        //@ check !(b.compareTo(a) > 0);
        //@ check a.compareTo(a) != 0;
        //@ check !(c.compareTo(a) < 0);
        boolean e = a.equals(b);
        //@ check e;
    }

    public static void wrong_random() {
        UUID r = UUID.randomUUID();
        //@ check r.version() != 4;
        //@ check r.variant() != 2;
        String s = r.toString();
        //@ check s.length() != 36;
    }
}
