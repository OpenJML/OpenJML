import java.nio.charset.*;
import java.nio.*;

public class TestCharset {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        names(StandardCharsets.UTF_8);
        wrong_names_1(StandardCharsets.UTF_8);
        wrong_names_2(StandardCharsets.UTF_8);
        wrong_names_3(StandardCharsets.UTF_8);
        wrong_names_4(StandardCharsets.UTF_8);
        nullName();
        wrong_nullName_1();
        wrong_nullName_2();
        fallback(StandardCharsets.UTF_8);
        wrong_fallback(StandardCharsets.UTF_8);
        equality(StandardCharsets.UTF_8);
        wrong_equality_1(StandardCharsets.UTF_8);
        wrong_equality_2(StandardCharsets.UTF_8);
        wrong_equality_3(StandardCharsets.UTF_8);
        wrong_equality_4(StandardCharsets.UTF_8);
        coding(StandardCharsets.UTF_8);
        wrong_coding_1(StandardCharsets.UTF_8);
        wrong_coding_2(StandardCharsets.UTF_8);
        wrong_coding_3(StandardCharsets.UTF_8);
        wrong_coding_4(StandardCharsets.UTF_8);
        defaultCharset();
        wrong_defaultCharset();
        encodeBuffer(StandardCharsets.UTF_8, CharBuffer.wrap("ab"));
        wrong_encodeBuffer_1(StandardCharsets.UTF_8, CharBuffer.wrap("ab"));
        wrong_encodeBuffer_2(StandardCharsets.UTF_8, CharBuffer.wrap("ab"));
        containsItself(StandardCharsets.UTF_8);
        wrong_contains(StandardCharsets.US_ASCII, StandardCharsets.UTF_8);
        sameHash(Charset.forName("UTF-8"));
        System.out.println("DONE");
    }

    // Calls the protected constructor
    abstract static class MyCharset extends Charset {
        public MyCharset(String name, String /*@ nullable */ [] aliases) {
            super(name, aliases);
            //@ check this != null;
        }
    }

    public static void names(Charset c) {
        String s = c.name();
        //@ check s == c.name();
        String t = c.toString();
        //@ check t == s;
        String d = c.displayName(), e = c.displayName(java.util.Locale.ROOT);
        //@ check d != null & e != null;
        java.util.Set<String> a = c.aliases();
        //@ check a != null;
    }

    public static void nullName() {
        boolean thrown = false;
        try { Charset.forName(null); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { Charset.isSupported(null); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void fallback(Charset c) {
        /*@ nullable */ Charset d = Charset.forName("??", c);
        //@ check d != null;
    }

    public static void equality(Charset c) {
        boolean b = c.equals(c);
        //@ check b;
        boolean d = c.equals(null);
        //@ check !d;
        boolean e = c.equals("x");
        //@ check !e;
        int n = c.compareTo(c);
        //@ check n == 0;
    }

    public static void coding(Charset c) {
        java.nio.ByteBuffer b = c.encode("abc");
        //@ check b != null;
        java.nio.CharBuffer d = c.decode(b);
        //@ check d != null;
        boolean x = c.canEncode() | c.isRegistered() | c.contains(c);
        CharsetDecoder p = c.newDecoder();
        //@ check p != null;
        CharsetEncoder q = c.newEncoder();
        //@ check q != null;
    }

    public static void defaultCharset() {
        Charset c = Charset.defaultCharset();
        //@ check c == Charset.defaultCharset();
    }

    public static void wrong_names_1(Charset c) {
        String s = c.name();
        //@ check s != c.name();
    }

    public static void wrong_names_2(Charset c) {
        String s = c.name();
        String t = c.toString();
        //@ check t != s;
    }

    public static void wrong_names_3(Charset c) {
        String s = c.name();
        String t = c.toString();
        String d = c.displayName(), e = c.displayName(java.util.Locale.ROOT);
        //@ check !(d != null & e != null);
    }

    public static void wrong_names_4(Charset c) {
        String s = c.name();
        String t = c.toString();
        String d = c.displayName(), e = c.displayName(java.util.Locale.ROOT);
        java.util.Set<String> a = c.aliases();
        //@ check a == null;
    }

    public static void wrong_nullName_1() {
        boolean thrown = false;
        try { Charset.forName(null); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_nullName_2() {
        boolean thrown = false;
        try { Charset.forName(null); } catch (IllegalArgumentException e) { thrown = true; }
        thrown = false;
        try { Charset.isSupported(null); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_fallback(Charset c) {
        /*@ nullable */ Charset d = Charset.forName("??", c);
        //@ check d == null;
    }

    public static void wrong_equality_1(Charset c) {
        boolean b = c.equals(c);
        //@ check !b;
    }

    public static void wrong_equality_2(Charset c) {
        boolean b = c.equals(c);
        boolean d = c.equals(null);
        //@ check d;
    }

    public static void wrong_equality_3(Charset c) {
        boolean b = c.equals(c);
        boolean d = c.equals(null);
        boolean e = c.equals("x");
        //@ check e;
    }

    public static void wrong_equality_4(Charset c) {
        boolean b = c.equals(c);
        boolean d = c.equals(null);
        boolean e = c.equals("x");
        int n = c.compareTo(c);
        //@ check n != 0;
    }

    public static void wrong_coding_1(Charset c) {
        java.nio.ByteBuffer b = c.encode("abc");
        //@ check b == null;
    }

    public static void wrong_coding_2(Charset c) {
        java.nio.ByteBuffer b = c.encode("abc");
        java.nio.CharBuffer d = c.decode(b);
        //@ check d == null;
    }

    public static void wrong_coding_3(Charset c) {
        java.nio.ByteBuffer b = c.encode("abc");
        java.nio.CharBuffer d = c.decode(b);
        boolean x = c.canEncode() | c.isRegistered() | c.contains(c);
        CharsetDecoder p = c.newDecoder();
        //@ check p == null;
    }

    public static void wrong_coding_4(Charset c) {
        java.nio.ByteBuffer b = c.encode("abc");
        java.nio.CharBuffer d = c.decode(b);
        boolean x = c.canEncode() | c.isRegistered() | c.contains(c);
        CharsetDecoder p = c.newDecoder();
        CharsetEncoder q = c.newEncoder();
        //@ check q == null;
    }

    public static void wrong_defaultCharset() {
        Charset c = Charset.defaultCharset();
        //@ check c != Charset.defaultCharset();
    }

    public static void encodeBuffer(Charset c, CharBuffer b) {
        ByteBuffer d = c.encode(b);
        //@ check d != null;
        java.util.SortedMap<String,Charset> m = Charset.availableCharsets();
        //@ check m != null;
    }

    public static void wrong_encodeBuffer_1(Charset c, CharBuffer b) {
        ByteBuffer d = c.encode(b);
        //@ check d == null;
    }

    public static void wrong_encodeBuffer_2(Charset c, CharBuffer b) {
        ByteBuffer d = c.encode(b);
        java.util.SortedMap<String,Charset> m = Charset.availableCharsets();
        //@ check m == null;
    }

    public static void containsItself(Charset c) {
        boolean b = c.contains(c);
        //@ check b;
    }

    public static void wrong_contains(Charset c, Charset d) {
        boolean b = c.contains(d);
        //@ check b;
    }

    public static void sameHash(Charset x) {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }
}
