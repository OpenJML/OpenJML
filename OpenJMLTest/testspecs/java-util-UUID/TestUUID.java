import java.util.UUID;

public class TestUUID {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        bits();
        timeBased();
        notTimeBased();
        compare();
        random();
        System.out.println("DONE");
    }

    public static void bits() {
        UUID u = new UUID(0x123456789abcdef0L, 0x0fedcba987654321L);
        //@ assert u.getMostSignificantBits() == 0x123456789abcdef0L;
        //@ assert u.getLeastSignificantBits() == 0x0fedcba987654321L;
        //@ assert u.version() == 0x0d;
        //@ assert u.variant() == 0;
        UUID v = new UUID(0x123456789abcdef0L, 0x0fedcba987654321L);
        boolean b = u.equals(v);
        //@ assert b;
        //@ assert u.hashCode() == v.hashCode();
    }

    public static void timeBased() {
        UUID u = new UUID(0x0000000000001000L, 0x8000000000000005L);
        //@ assert u.version() == 1;
        //@ assert u.variant() == 2;
        long n = u.node();
        //@ assert n == 5;
        int c = u.clockSequence();
        //@ assert c == 0;
    }

    public static void notTimeBased() {
        UUID u = new UUID(0x0000000000004000L, 0x8000000000000005L);
        //@ assert u.version() == 4;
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
        //@ assert a.compareTo(b) < 0;
        //@ assert b.compareTo(a) > 0;
        //@ assert a.compareTo(a) == 0;
        //@ assert c.compareTo(a) < 0;
        boolean e = a.equals(b);
        //@ assert !e;
    }

    public static void random() {
        UUID r = UUID.randomUUID();
        //@ assert r.version() == 4;
        //@ assert r.variant() == 2;
        String s = r.toString();
        //@ assert s.length() == 36;
    }
}
