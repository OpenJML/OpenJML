import java.util.*;

public class TestHexFormat {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        plain();
        with(":");
        lower(HexFormat.of());
        nullDelimiter(HexFormat.of(), null);
        nullPrefix(HexFormat.of(), null);
        nullSuffix(HexFormat.of(), null);
        format();
        formatDelimited();
        formatNone(HexFormat.of());
        formatRange();
        formatNull(HexFormat.of(), null);
        formatBadRange(HexFormat.of());
        parse();
        parseNull(HexFormat.of(), null);
        digits();
        lengths(HexFormat.of(), (byte)1, (short)1, 'a', 1, 1L);
        badDigits(HexFormat.of(), 17);
        isDigit();
        notDigit('g');
        tooManyDigits();
        nullDigits(null);
        System.out.println("DONE");
    }

    public static void plain() {
        HexFormat f = HexFormat.of();
        boolean a = f.isUpperCase();
        boolean b = f.delimiter().isEmpty();
        //@ check !a && b;
    }

    public static void with(String s) {
        HexFormat f = HexFormat.ofDelimiter(s).withPrefix("<").withSuffix(">").withUpperCase();
        boolean b = f.isUpperCase();
        //@ check b && f.delimiter() == s && f.prefix() == "<" && f.suffix() == ">";
    }

    public static void lower(HexFormat f) {
        HexFormat g = f.withLowerCase();
        boolean b = g.isUpperCase();
        //@ check !b && g.delimiter() == f.delimiter();
    }

    public static void nullDelimiter(HexFormat f, /*@ nullable */ String s) {
        //@ assume s == null;
        try {
            f.withDelimiter(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullPrefix(HexFormat f, /*@ nullable */ String s) {
        //@ assume s == null;
        try {
            f.withPrefix(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullSuffix(HexFormat f, /*@ nullable */ String s) {
        //@ assume s == null;
        try {
            f.withSuffix(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void format() {
        HexFormat f = HexFormat.of();
        String s = f.formatHex(new byte[]{1, 2});
        //@ check s.length() == 4;
    }

    public static void formatDelimited() {
        HexFormat f = HexFormat.ofDelimiter(":");
        String s = f.formatHex(new byte[]{1, 2, 3});
        //@ check s.length() == 8;
    }

    public static void formatNone(HexFormat f) {
        String s = f.formatHex(new byte[0]);
        //@ check s.length() == 0;
    }

    public static void formatRange() {
        HexFormat f = HexFormat.of();
        String s = f.formatHex(new byte[]{1, 2, 3}, 1, 2);
        //@ check s.length() == 2;
    }

    public static void formatNull(HexFormat f, byte /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            f.formatHex(b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void formatBadRange(HexFormat f) {
        try {
            f.formatHex(new byte[3], 2, 1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void parse() {
        HexFormat f = HexFormat.of();
        try {
            byte[] b = f.parseHex("0a0b");
            //@ check b.length == 2;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void parseNull(HexFormat f, /*@ nullable */ String s) {
        //@ assume s == null;
        try {
            f.parseHex(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void digits() {
        HexFormat f = HexFormat.of();
        char a = f.toLowHexDigit(10);
        char b = f.withUpperCase().toLowHexDigit(10);
        char c = f.toLowHexDigit(7);
        char d = f.toHighHexDigit(7);
        //@ check a == 'a' && b == 'A' && c == '7' && d == '0';
    }

    public static void lengths(HexFormat f, byte b, short s, char c, int i, long n) {
        String x = f.toHexDigits(b) + f.toHexDigits(s) + f.toHexDigits(c);
        String y = f.toHexDigits(i);
        String z = f.toHexDigits(n);
        String w = f.toHexDigits(n, 3);
        //@ check x.length() == 10 && y.length() == 8;
        //@ check z.length() == 16 && w.length() == 3;
    }

    public static void badDigits(HexFormat f, int n) {
        //@ assume n > 16;
        try {
            f.toHexDigits(1L, n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void isDigit() {
        boolean a = HexFormat.isHexDigit('f');
        boolean b = HexFormat.isHexDigit('g');
        int n = HexFormat.fromHexDigit('f');
        int m = HexFormat.fromHexDigit('C');
        //@ check a && !b && n == 15 && m == 12;
    }

    public static void notDigit(int c) {
        //@ assume c == 'g';
        try {
            HexFormat.fromHexDigit(c);
            //@ unreachable;
        } catch (NumberFormatException e) {
        }
    }

    public static void tooManyDigits() {
        try {
            HexFormat.fromHexDigits("123456789");
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullDigits(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            HexFormat.fromHexDigitsToLong(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
