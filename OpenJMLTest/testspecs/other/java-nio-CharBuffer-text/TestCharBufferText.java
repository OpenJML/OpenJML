import java.nio.*;

// Part of the test of java.nio.CharBuffer, split because of its running time
public class TestCharBufferText {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        compare();
        wrong_compare_1();
        wrong_compare_2();
        sequence();
        wrong_sequence_1();
        wrong_sequence_2();
        wrong_sequence_3();
        wrong_sequence_4();
        string();
        wrong_string_1();
        wrong_string_2();
        append();
        wrong_append();
        putString(CharBuffer.allocate(8), "abc");
        wrong_putString(CharBuffer.allocate(8), "abc");
        full(CharBuffer.allocate(2), "abc");
        wrong_full(CharBuffer.allocate(2), "abc");
        read();
        wrong_read();
        readEmpty();
        wrong_readEmpty();
        wrapSequence();
        wrong_wrapSequence_1();
        wrong_wrapSequence_2();
        wrapSequenceAny("xy");
        wrong_wrapSequenceAny("xy");
        putStringRange(CharBuffer.allocate(4), "abcd");
        wrong_putStringRange_1(CharBuffer.allocate(4), "abcd");
        wrong_putStringRange_2(CharBuffer.allocate(4), "abcd");
        badStringRange(CharBuffer.allocate(4), "abcd");
        wrong_badStringRange(CharBuffer.allocate(4), "abcd");
        appendRange(CharBuffer.allocate(8), "abcd");
        wrong_appendRange_1(CharBuffer.allocate(8), "abcd");
        wrong_appendRange_2(CharBuffer.allocate(8), "abcd");
        appendNullRange(CharBuffer.allocate(8));
        wrong_appendNullRange(CharBuffer.allocate(8));
        appendTooMuch(CharBuffer.allocate(3), "abcd");
        wrong_appendTooMuch(CharBuffer.allocate(3), "abcd");
        System.out.println("DONE");
    }

    public static void compare() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(2), c = CharBuffer.allocate(3);
        boolean e = b.equals(b), f = b.equals(null);
        //@ check e & !f;
        int m = b.mismatch(c), k = b.compareTo(c), h = b.hashCode();
        //@ check -1 <= m <= 3;
        String s = b.toString();
        java.nio.ByteOrder o = b.order();
    }

    public static void sequence() throws java.io.IOException {
        CharBuffer b = CharBuffer.wrap(new char[]{ 'a', 'b', 'c', 'd' });
        b.get();
        //@ check b.length() == 3 & !b.isEmpty();
        char c = b.charAt(1);
        //@ check c == 'c';
        CharBuffer t = b.subSequence(1, 3);
        //@ check t.position() == 2 & t.length() == 2;
        char d = t.get();
        //@ check d == 'c';
    }

    public static void string() throws java.io.IOException {
        CharBuffer b = CharBuffer.wrap("abcd", 1, 3);
        //@ check b.isReadOnly() & b.position() == 1 & b.limit() == 3;
        String s = b.toString();
        //@ check s.length() == 2;
    }

    public static void append() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(8);
        b.append('x').append(null);
        //@ check b.position() == 5;
    }

    public static void putString(CharBuffer b, String s) throws java.io.IOException {
        if (b.isReadOnly() || b.remaining() < s.length()) return;
        int p = b.position();
        b.put(s);
        //@ check b.position() == p + s.length();
    }

    public static void full(CharBuffer b, String s) throws java.io.IOException {
        if (b.isReadOnly() || b.remaining() >= s.length()) return;
        boolean thrown = false;
        try { b.append(s); } catch (BufferOverflowException e) { thrown = true; }
        //@ check thrown;
    }

    public static void read() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(8), c = CharBuffer.allocate(2);
        int n = b.read(c);
        //@ check n == 2;
    }

    public static void readEmpty() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(8), c = CharBuffer.allocate(0);
        int m = c.read(b);
        //@ check m == -1;
    }

    public static void wrong_compare_1() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(2), c = CharBuffer.allocate(3);
        boolean e = b.equals(b), f = b.equals(null);
        //@ check !(e & !f);
    }

    public static void wrong_compare_2() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(2), c = CharBuffer.allocate(3);
        boolean e = b.equals(b), f = b.equals(null);
        int m = b.mismatch(c), k = b.compareTo(c), h = b.hashCode();
        //@ check !(-1 <= m <= 3);
    }

    public static void wrong_sequence_1() throws java.io.IOException {
        CharBuffer b = CharBuffer.wrap(new char[]{ 'a', 'b', 'c', 'd' });
        b.get();
        //@ check !(b.length() == 3 & !b.isEmpty());
    }

    public static void wrong_sequence_2() throws java.io.IOException {
        CharBuffer b = CharBuffer.wrap(new char[]{ 'a', 'b', 'c', 'd' });
        b.get();
        char c = b.charAt(1);
        //@ check !(c == 'c');
    }

    public static void wrong_sequence_3() throws java.io.IOException {
        CharBuffer b = CharBuffer.wrap(new char[]{ 'a', 'b', 'c', 'd' });
        b.get();
        char c = b.charAt(1);
        CharBuffer t = b.subSequence(1, 3);
        //@ check !(t.position() == 2 & t.length() == 2);
    }

    public static void wrong_sequence_4() throws java.io.IOException {
        CharBuffer b = CharBuffer.wrap(new char[]{ 'a', 'b', 'c', 'd' });
        b.get();
        char c = b.charAt(1);
        CharBuffer t = b.subSequence(1, 3);
        char d = t.get();
        //@ check !(d == 'c');
    }

    public static void wrong_string_1() throws java.io.IOException {
        CharBuffer b = CharBuffer.wrap("abcd", 1, 3);
        //@ check !(b.isReadOnly() & b.position() == 1 & b.limit() == 3);
    }

    public static void wrong_string_2() throws java.io.IOException {
        CharBuffer b = CharBuffer.wrap("abcd", 1, 3);
        String s = b.toString();
        //@ check s.length() != 2;
    }

    public static void wrong_append() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(8);
        b.append('x').append(null);
        //@ check b.position() != 5;
    }

    public static void wrong_putString(CharBuffer b, String s) throws java.io.IOException {
        if (b.isReadOnly() || b.remaining() < s.length()) return;
        int p = b.position();
        b.put(s);
        //@ check !(b.position() == p + s.length());
    }

    public static void wrong_full(CharBuffer b, String s) throws java.io.IOException {
        if (b.isReadOnly() || b.remaining() >= s.length()) return;
        boolean thrown = false;
        try { b.append(s); } catch (BufferOverflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_read() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(8), c = CharBuffer.allocate(2);
        int n = b.read(c);
        //@ check n != 2;
    }

    public static void wrong_readEmpty() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(8), c = CharBuffer.allocate(0);
        int m = c.read(b);
        //@ check m != -1;
    }

    public static void wrapSequence() throws java.io.IOException {
        CharBuffer b = CharBuffer.wrap("abcd");
        //@ check b.position() == 0 & b.limit() == 4 & b.capacity() == 4;
        //@ check b.isReadOnly();
    }

    public static void wrapSequenceAny(CharSequence s) throws java.io.IOException {
        CharBuffer b = CharBuffer.wrap(s);
        int n = b.remaining();
        //@ check n == s.length();
    }

    public static void putStringRange(CharBuffer b, String s) throws java.io.IOException {
        //@ assume !b.isReadOnly() & s.length() == 4 & b.remaining() == 4;
        int p = b.position();
        CharBuffer r = b.put(s, 1, 3);
        //@ check r == b;
        int q = b.position();
        //@ check q == p + 2;
    }

    public static void badStringRange(CharBuffer b, String s) throws java.io.IOException {
        //@ assume !b.isReadOnly() & s.length() == 4 & b.remaining() == 4;
        boolean thrown = false;
        try { b.put(s, 3, 5); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void appendRange(CharBuffer b, String s) throws java.io.IOException {
        //@ assume !b.isReadOnly() & s.length() == 4 & b.remaining() == 8;
        int p = b.position();
        CharBuffer r = b.append(s, 1, 4);
        //@ check r == b;
        int q = b.position();
        //@ check q == p + 3;
    }

    public static void appendNullRange(CharBuffer b) throws java.io.IOException {
        //@ assume !b.isReadOnly() & b.remaining() == 8;
        int p = b.position();
        b.append(null, 0, 2);
        int q = b.position();
        //@ check q == p + 2;
    }

    public static void appendTooMuch(CharBuffer b, String s) throws java.io.IOException {
        //@ assume !b.isReadOnly() & s.length() == 4 & b.remaining() == 3;
        boolean thrown = false;
        try { b.append(s, 0, 4); } catch (BufferOverflowException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_wrapSequence_1() throws java.io.IOException {
        CharBuffer b = CharBuffer.wrap("abcd");
        //@ check !(b.position() == 0 & b.limit() == 4 & b.capacity() == 4);
    }

    public static void wrong_wrapSequence_2() throws java.io.IOException {
        CharBuffer b = CharBuffer.wrap("abcd");
        //@ check !b.isReadOnly();
    }

    public static void wrong_wrapSequenceAny(CharSequence s) throws java.io.IOException {
        CharBuffer b = CharBuffer.wrap(s);
        int n = b.remaining();
        //@ check n != s.length();
    }

    public static void wrong_putStringRange_1(CharBuffer b, String s) throws java.io.IOException {
        //@ assume !b.isReadOnly() & s.length() == 4 & b.remaining() == 4;
        int p = b.position();
        CharBuffer r = b.put(s, 1, 3);
        //@ check r != b;
    }

    public static void wrong_putStringRange_2(CharBuffer b, String s) throws java.io.IOException {
        //@ assume !b.isReadOnly() & s.length() == 4 & b.remaining() == 4;
        int p = b.position();
        CharBuffer r = b.put(s, 1, 3);
        int q = b.position();
        //@ check !(q == p + 2);
    }

    public static void wrong_badStringRange(CharBuffer b, String s) throws java.io.IOException {
        //@ assume !b.isReadOnly() & s.length() == 4 & b.remaining() == 4;
        boolean thrown = false;
        try { b.put(s, 3, 5); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_appendRange_1(CharBuffer b, String s) throws java.io.IOException {
        //@ assume !b.isReadOnly() & s.length() == 4 & b.remaining() == 8;
        int p = b.position();
        CharBuffer r = b.append(s, 1, 4);
        //@ check r != b;
    }

    public static void wrong_appendRange_2(CharBuffer b, String s) throws java.io.IOException {
        //@ assume !b.isReadOnly() & s.length() == 4 & b.remaining() == 8;
        int p = b.position();
        CharBuffer r = b.append(s, 1, 4);
        int q = b.position();
        //@ check !(q == p + 3);
    }

    public static void wrong_appendNullRange(CharBuffer b) throws java.io.IOException {
        //@ assume !b.isReadOnly() & b.remaining() == 8;
        int p = b.position();
        b.append(null, 0, 2);
        int q = b.position();
        //@ check !(q == p + 2);
    }

    public static void wrong_appendTooMuch(CharBuffer b, String s) throws java.io.IOException {
        //@ assume !b.isReadOnly() & s.length() == 4 & b.remaining() == 3;
        boolean thrown = false;
        try { b.append(s, 0, 4); } catch (BufferOverflowException e) { thrown = true; }
        //@ check !thrown;
    }
}
