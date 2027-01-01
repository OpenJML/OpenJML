import java.util.*;
import java.time.Instant;

public class TestDate {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        now();
        ofTime(5);
        setTime(new Date(5), 7);
        order();
        orderSymbolic(new Date(5), new Date(6));
        beforeNull(new Date(5), null);
        afterNull(new Date(5), null);
        compareToNull(new Date(5), null);
        equality();
        copy(new Date(5));
        instants(new Date(5));
        ofInstant();
        ofFarInstant();
        ofNullInstant(null);
        fields(new Date(5));
        parseNull(null);
        parse("Sat, 12 Aug 1995 13:30:00 GMT");
        System.out.println("DONE");
    }

    public static void now() {
        Date d = new Date();
        //@ check d != null;
    }

    public static void ofTime(long n) {
        Date d = new Date(n);
        long m = d.getTime();
        //@ check m == n;
    }

    public static void setTime(Date d, long n) {
        d.setTime(n);
        long m = d.getTime();
        //@ check m == n;
    }

    public static void order() {
        Date a = new Date(5);
        Date b = new Date(7);
        boolean c = a.before(b);
        boolean e = a.after(b);
        int n = a.compareTo(b);
        //@ check c && !e && n == -1;
    }

    public static void orderSymbolic(Date a, Date b) {
        int n = a.compareTo(b);
        //@ check (n < 0) == a.before(b) && (n > 0) == a.after(b);
    }

    public static void beforeNull(Date d, /*@ nullable */ Date x) {
        //@ assume x == null;
        try {
            d.before(x);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void afterNull(Date d, /*@ nullable */ Date x) {
        //@ assume x == null;
        try {
            d.after(x);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void compareToNull(Date d, /*@ nullable */ Date x) {
        //@ assume x == null;
        try {
            d.compareTo(x);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void equality() {
        Date a = new Date(5);
        Date b = new Date(5);
        Date c = new Date(6);
        boolean d = a.equals(b);
        boolean e = a.equals(c);
        boolean f = a.equals(null);
        //@ check d && !e && !f;
    }

    public static void copy(Date d) {
        Object x = d.clone();
        //@ check x != d && x instanceof Date && ((Date) x).getTime() == d.getTime();
    }

    public static void instants(Date d) {
        Instant i = d.toInstant();
        long n = i.toEpochMilli();
        //@ check n == d.getTime();
    }

    public static void ofInstant() {
        Instant i = Instant.ofEpochMilli(77);
        Date d = Date.from(i);
        long n = d.getTime();
        //@ check n == 77;
    }

    public static void ofFarInstant() {
        Instant i = Instant.ofEpochSecond(31556889864403199L);
        try {
            Date.from(i);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void ofNullInstant(/*@ nullable */ Instant i) {
        //@ assume i == null;
        try {
            Date.from(i);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void fields(Date d) {
        @SuppressWarnings("deprecation") int a = d.getMonth();
        @SuppressWarnings("deprecation") int b = d.getDate();
        @SuppressWarnings("deprecation") int c = d.getDay();
        @SuppressWarnings("deprecation") int e = d.getHours();
        @SuppressWarnings("deprecation") int f = d.getMinutes();
        @SuppressWarnings("deprecation") int g = d.getSeconds();
        //@ check 0 <= a <= 11 && 1 <= b <= 31 && 0 <= c <= 6;
        //@ check 0 <= e <= 23 && 0 <= f <= 59 && 0 <= g <= 61;
    }

    public static void parseNull(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            @SuppressWarnings("deprecation") long n = Date.parse(s);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void parse(String s) {
        try {
            @SuppressWarnings("deprecation") long n = Date.parse(s);
            @SuppressWarnings("deprecation") Date d = new Date(s);
            //@ check d != null;
        } catch (IllegalArgumentException e) {
        }
    }
}
