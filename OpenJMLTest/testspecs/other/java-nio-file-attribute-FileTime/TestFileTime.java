import java.nio.file.attribute.*;
import java.util.concurrent.TimeUnit;

public class TestFileTime {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        millis(1234567890123L);
        wrong_millis_1(1234567890123L);
        wrong_millis_2(1234567890123L);
        wrong_millis_3(1234567890123L);
        wrong_millis_4(1234567890123L);
        order();
        wrong_order_1();
        wrong_order_2();
        equality(FileTime.fromMillis(-3));
        wrong_equality_1(FileTime.fromMillis(-3));
        wrong_equality_2(FileTime.fromMillis(-3));
        wrong_equality_3(FileTime.fromMillis(-3));
        others(FileTime.fromMillis(-3));
        wrong_others_1(FileTime.fromMillis(-3));
        wrong_others_2(FileTime.fromMillis(-3));
        sameHash(FileTime.fromMillis(5));
        System.out.println("DONE");
    }

    public static void millis(long n) {
        FileTime t = FileTime.fromMillis(n);
        //@ check t.toMillis() == n;
        FileTime u = FileTime.from(n, TimeUnit.MILLISECONDS);
        //@ check u.toMillis() == n;
        //@ check u != t;
        long m = t.to(TimeUnit.MILLISECONDS);
        //@ check m == n;
    }

    public static void order() {
        FileTime t = FileTime.fromMillis(5), u = FileTime.fromMillis(7);
        int c = t.compareTo(u);
        //@ check c < 0;
        int d = u.compareTo(t);
        //@ check d > 0;
    }

    public static void equality(FileTime t) {
        boolean b = t.equals(t);
        //@ check b;
        boolean c = t.equals(null);
        //@ check !c;
        boolean d = t.equals("x");
        //@ check !d;
    }

    public static void others(FileTime t) {
        java.time.Instant i = t.toInstant();
        FileTime u = FileTime.from(i);
        //@ check u != t;
        String s = u.toString();
        //@ check s != null;
    }

    public static void wrong_millis_1(long n) {
        FileTime t = FileTime.fromMillis(n);
        //@ check t.toMillis() != n;
    }

    public static void wrong_millis_2(long n) {
        FileTime t = FileTime.fromMillis(n);
        FileTime u = FileTime.from(n, TimeUnit.MILLISECONDS);
        //@ check u.toMillis() != n;
    }

    public static void wrong_millis_3(long n) {
        FileTime t = FileTime.fromMillis(n);
        FileTime u = FileTime.from(n, TimeUnit.MILLISECONDS);
        //@ check u == t;
    }

    public static void wrong_millis_4(long n) {
        FileTime t = FileTime.fromMillis(n);
        FileTime u = FileTime.from(n, TimeUnit.MILLISECONDS);
        long m = t.to(TimeUnit.MILLISECONDS);
        //@ check m != n;
    }

    public static void wrong_order_1() {
        FileTime t = FileTime.fromMillis(5), u = FileTime.fromMillis(7);
        int c = t.compareTo(u);
        //@ check !(c < 0);
    }

    public static void wrong_order_2() {
        FileTime t = FileTime.fromMillis(5), u = FileTime.fromMillis(7);
        int c = t.compareTo(u);
        int d = u.compareTo(t);
        //@ check !(d > 0);
    }

    public static void wrong_equality_1(FileTime t) {
        boolean b = t.equals(t);
        //@ check !b;
    }

    public static void wrong_equality_2(FileTime t) {
        boolean b = t.equals(t);
        boolean c = t.equals(null);
        //@ check c;
    }

    public static void wrong_equality_3(FileTime t) {
        boolean b = t.equals(t);
        boolean c = t.equals(null);
        boolean d = t.equals("x");
        //@ check d;
    }

    public static void wrong_others_1(FileTime t) {
        java.time.Instant i = t.toInstant();
        FileTime u = FileTime.from(i);
        //@ check u == t;
    }

    public static void wrong_others_2(FileTime t) {
        java.time.Instant i = t.toInstant();
        FileTime u = FileTime.from(i);
        String s = u.toString();
        //@ check s == null;
    }

    public static void sameHash(FileTime x) {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }
}
