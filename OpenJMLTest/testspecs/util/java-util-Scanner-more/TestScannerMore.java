import java.util.*;
import java.io.*;
import java.nio.charset.*;
import java.util.regex.*;

public class TestScannerMore {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        make("a b");
        useRadix(new Scanner("1 ab 2 true 3.5"), 16);
        badRadix(new Scanner("1 ab 2 true 3.5"), 40);
        settings(new Scanner("1 ab 2 true 3.5"));
        delimiter(new Scanner("1 ab 2 true 3.5"), Pattern.compile(","));
        delimiterNull(new Scanner("1 ab 2 true 3.5"));
        sourceNull(null);
        charsetNull();
        read(new Scanner("1 ab 2 true 3.5"));
        readClosed();
        hasNextClosed();
        hasRadix(new Scanner("1 ab 2 true 3.5"));
        horizon(new Scanner("1 ab 2 true 3.5"), -1);
        skipNull(new Scanner("1 ab 2 true 3.5"));
        findNull(new Scanner("1 ab 2 true 3.5"));
        remove(new Scanner("1 ab 2 true 3.5"));
        lines(new Scanner("a\nb"));
        error(new Scanner("1 ab 2 true 3.5"));
        streams(new Scanner("1 ab 2 true 3.5"));
        System.out.println("DONE");
    }

    public static void make(String x) {
        Scanner s = new Scanner(x);
        int r = s.radix();
        //@ check r == 10;
        Scanner q = new Scanner(new ByteArrayInputStream(new byte[]{65}), StandardCharsets.UTF_8);
        boolean b = q.hasNext();
        Scanner p = new Scanner(new StringReader(x));
        int n = p.radix();
        //@ check n == 10;
    }

    public static void useRadix(Scanner s, int r) {
        //@ assume 2 <= r <= 36;
        Scanner q = s.useRadix(r);
        int n = s.radix();
        //@ check q == s && n == r;
    }

    public static void badRadix(Scanner s, int r) {
        //@ assume r > 36;
        try {
            s.useRadix(r);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void settings(Scanner s) {
        s.useRadix(8).useLocale(Locale.ROOT);
        int n = s.radix();
        //@ check n == 8;
        Scanner q = s.reset();
        int m = s.radix();
        //@ check q == s && m == 10;
    }

    public static void delimiter(Scanner s, Pattern p) {
        s.useDelimiter(p);
        Pattern q = s.delimiter();
        //@ check q == p;
    }

    public static void delimiterNull(Scanner s) {
        try {
            s.useDelimiter((String)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void sourceNull(/*@ nullable */ String x) {
        //@ assume x == null;
        try {
            new Scanner(x);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void charsetNull() {
        try {
            new Scanner(new ByteArrayInputStream(new byte[0]), (String)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void read(Scanner s) {
        //-RAC@ assume s.isOpen;
        try {
            if (s.hasNextInt()) {
                int n = s.nextInt();
            }
            int r = s.radix();
            String x = s.next();
            int q = s.radix();
            //@ check q == r && x != null;
        } catch (NoSuchElementException e) {
        }
    }

    public static void readClosed() {
        Scanner s = new Scanner("a");
        s.close();
        try {
            s.next();
            //@ unreachable;
        } catch (IllegalStateException e) {
        }
    }

    public static void hasNextClosed() {
        Scanner s = new Scanner("1");
        s.close();
        try {
            s.hasNextInt();
            //@ unreachable;
        } catch (IllegalStateException e) {
        }
    }

    public static void hasRadix(Scanner s) {
        //-RAC@ assume s.isOpen;
        try {
            s.hasNextInt(1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void horizon(Scanner s, int n) {
        //-RAC@ assume s.isOpen;
        //@ assume n < 0;
        try {
            s.findWithinHorizon("a", n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void skipNull(Scanner s) {
        //-RAC@ assume s.isOpen;
        try {
            s.skip((Pattern)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void findNull(Scanner s) {
        //-RAC@ assume s.isOpen;
        try {
            s.findInLine((String)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void remove(Scanner s) {
        try {
            s.remove();
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void lines(Scanner s) {
        //-RAC@ assume s.isOpen;
        try {
            if (s.hasNextLine()) {
                String x = s.nextLine();
                //@ check x != null;
            }
        } catch (NoSuchElementException e) {
        }
    }

    public static void error(Scanner s) {
        /*@ nullable */ IOException e = s.ioException();
        try {
            MatchResult m = s.match();
            //@ check m != null;
        } catch (IllegalStateException x) {
        }
    }

    public static void streams(Scanner s) {
        //-RAC@ assume s.isOpen;
        Object t = s.tokens();
        Object u = s.findAll(Pattern.compile("a"));
        //@ check t != u;
    }
}
