import java.nio.*;

public class TestCharBuffer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        allocate();
        wrong_allocate_1();
        wrong_allocate_2();
        badAllocate();
        wrong_badAllocate();
        wrap();
        wrong_wrap_1();
        wrong_wrap_2();
        views();
        wrong_views_1();
        wrong_views_2();
        wrong_views_3();
        wrong_views_4();
        readOnly();
        wrong_readOnly_1();
        wrong_readOnly_2();
        getPut();
        wrong_getPut_1();
        wrong_getPut_2();
        wrong_getPut_3();
        wrong_getPut_4();
        ends();
        wrong_ends_1();
        wrong_ends_2();
        wrong_ends_3();
        getArray();
        wrong_getArray_1();
        wrong_getArray_2();
        wrong_getArray_3();
        putArray();
        wrong_putArray_1();
        wrong_putArray_2();
        putBuffer();
        wrong_putBuffer_1();
        wrong_putBuffer_2();
        compact();
        wrong_compact_1();
        wrong_compact_2();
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
        System.out.println("DONE");
    }

    public static void allocate() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(4);
        //@ check b.position() == 0 & b.limit() == 4 & b.capacity() == 4;
        //@ check b.hasArray() & !b.isReadOnly() & !b.isDirect();
    }

    public static void badAllocate() throws java.io.IOException {
        boolean thrown = false;
        try { CharBuffer.allocate(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrap() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.wrap(a, 2, 3);
        //@ check b.position() == 2 & b.limit() == 5 & b.capacity() == 6;
        char[] h = b.array();
        //@ check h == a;
    }

    public static void views() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.wrap(a);
        b.position(2);
        CharBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check s.position() == 0 & s.capacity() == 4;
        //@ check d.position() == 2 & d.capacity() == 6;
        //@ check t.position() == 0 & t.capacity() == 3;
        char x = s.get(), y = t.get(1);
        //@ check x == 'c' & y == 'c';
    }

    public static void readOnly() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(4).asReadOnlyBuffer();
        //@ check b.isReadOnly() & !b.hasArray();
        boolean thrown = false;
        try { b.put('a'); } catch (ReadOnlyBufferException e) { thrown = true; }
        //@ check thrown;
    }

    public static void getPut() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(4);
        b.put('e').put(3, 'f');
        //@ check b.position() == 1;
        char x = b.get(0), y = b.get(3);
        //@ check x == 'e' & y == 'f';
        b.flip();
        //@ check b.position() == 0 & b.limit() == 1;
        char z = b.get();
        //@ check z == 'e';
    }

    public static void ends() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(1);
        b.put('a');
        boolean thrown = false;
        try { b.put('a'); } catch (BufferOverflowException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { b.get(); } catch (BufferUnderflowException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { b.get(1); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void getArray() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.wrap(a);
        char[] d = new char[3];
        b.position(1);
        b.get(d, 1, 2);
        //@ check d[1] == 'b' & d[2] == 'c' & b.position() == 3;
        b.get(4, d, 0, 1);
        //@ check d[0] == 'e' & d[1] == 'b' & b.position() == 3;
        b.get(d);
        //@ check d[2] == 'f' & b.position() == 6;
    }

    public static void putArray() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.allocate(8);
        b.put(a, 2, 3);
        char x = b.get(1);
        //@ check x == 'd' & b.position() == 3;
        b.put(6, a, 0, 2);
        x = b.get(7);
        //@ check x == 'b' & b.position() == 3;
    }

    public static void putBuffer() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.allocate(8), c = CharBuffer.wrap(a);
        c.position(4);
        b.put(c);
        char x = b.get(1);
        //@ check x == 'f' & b.position() == 2 & c.position() == 6;
        b.put(5, c, 1, 2);
        x = b.get(6);
        //@ check x == 'c' & b.position() == 2;
    }

    public static void compact() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.wrap(a);
        b.position(4);
        b.compact();
        //@ check b.position() == 2 & b.limit() == 6;
        //@ check a[0] == 'e' & a[1] == 'f';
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

    public static void wrong_allocate_1() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(4);
        //@ check !(b.position() == 0 & b.limit() == 4 & b.capacity() == 4);
    }

    public static void wrong_allocate_2() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(4);
        //@ check !(b.hasArray() & !b.isReadOnly() & !b.isDirect());
    }

    public static void wrong_badAllocate() throws java.io.IOException {
        boolean thrown = false;
        try { CharBuffer.allocate(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_wrap_1() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.wrap(a, 2, 3);
        //@ check !(b.position() == 2 & b.limit() == 5 & b.capacity() == 6);
    }

    public static void wrong_wrap_2() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.wrap(a, 2, 3);
        char[] h = b.array();
        //@ check h != a;
    }

    public static void wrong_views_1() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.wrap(a);
        b.position(2);
        CharBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check !(s.position() == 0 & s.capacity() == 4);
    }

    public static void wrong_views_2() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.wrap(a);
        b.position(2);
        CharBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check !(d.position() == 2 & d.capacity() == 6);
    }

    public static void wrong_views_3() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.wrap(a);
        b.position(2);
        CharBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check !(t.position() == 0 & t.capacity() == 3);
    }

    public static void wrong_views_4() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.wrap(a);
        b.position(2);
        CharBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        char x = s.get(), y = t.get(1);
        //@ check !(x == 'c' & y == 'c');
    }

    public static void wrong_readOnly_1() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(4).asReadOnlyBuffer();
        //@ check !(b.isReadOnly() & !b.hasArray());
    }

    public static void wrong_readOnly_2() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(4).asReadOnlyBuffer();
        boolean thrown = false;
        try { b.put('a'); } catch (ReadOnlyBufferException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_getPut_1() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(4);
        b.put('e').put(3, 'f');
        //@ check b.position() != 1;
    }

    public static void wrong_getPut_2() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(4);
        b.put('e').put(3, 'f');
        char x = b.get(0), y = b.get(3);
        //@ check !(x == 'e' & y == 'f');
    }

    public static void wrong_getPut_3() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(4);
        b.put('e').put(3, 'f');
        char x = b.get(0), y = b.get(3);
        b.flip();
        //@ check !(b.position() == 0 & b.limit() == 1);
    }

    public static void wrong_getPut_4() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(4);
        b.put('e').put(3, 'f');
        char x = b.get(0), y = b.get(3);
        b.flip();
        char z = b.get();
        //@ check !(z == 'e');
    }

    public static void wrong_ends_1() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(1);
        b.put('a');
        boolean thrown = false;
        try { b.put('a'); } catch (BufferOverflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_ends_2() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(1);
        b.put('a');
        boolean thrown = false;
        try { b.put('a'); } catch (BufferOverflowException e) { thrown = true; }
        thrown = false;
        try { b.get(); } catch (BufferUnderflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_ends_3() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(1);
        b.put('a');
        boolean thrown = false;
        try { b.put('a'); } catch (BufferOverflowException e) { thrown = true; }
        thrown = false;
        try { b.get(); } catch (BufferUnderflowException e) { thrown = true; }
        thrown = false;
        try { b.get(1); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_getArray_1() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.wrap(a);
        char[] d = new char[3];
        b.position(1);
        b.get(d, 1, 2);
        //@ check !(d[1] == 'b' & d[2] == 'c' & b.position() == 3);
    }

    public static void wrong_getArray_2() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.wrap(a);
        char[] d = new char[3];
        b.position(1);
        b.get(d, 1, 2);
        b.get(4, d, 0, 1);
        //@ check !(d[0] == 'e' & d[1] == 'b' & b.position() == 3);
    }

    public static void wrong_getArray_3() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.wrap(a);
        char[] d = new char[3];
        b.position(1);
        b.get(d, 1, 2);
        b.get(4, d, 0, 1);
        b.get(d);
        //@ check !(d[2] == 'f' & b.position() == 6);
    }

    public static void wrong_putArray_1() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.allocate(8);
        b.put(a, 2, 3);
        char x = b.get(1);
        //@ check !(x == 'd' & b.position() == 3);
    }

    public static void wrong_putArray_2() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.allocate(8);
        b.put(a, 2, 3);
        char x = b.get(1);
        b.put(6, a, 0, 2);
        x = b.get(7);
        //@ check !(x == 'b' & b.position() == 3);
    }

    public static void wrong_putBuffer_1() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.allocate(8), c = CharBuffer.wrap(a);
        c.position(4);
        b.put(c);
        char x = b.get(1);
        //@ check !(x == 'f' & b.position() == 2 & c.position() == 6);
    }

    public static void wrong_putBuffer_2() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.allocate(8), c = CharBuffer.wrap(a);
        c.position(4);
        b.put(c);
        char x = b.get(1);
        b.put(5, c, 1, 2);
        x = b.get(6);
        //@ check !(x == 'c' & b.position() == 2);
    }

    public static void wrong_compact_1() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.wrap(a);
        b.position(4);
        b.compact();
        //@ check !(b.position() == 2 & b.limit() == 6);
    }

    public static void wrong_compact_2() throws java.io.IOException {
        char[] a = new char[]{ 'a', 'b', 'c', 'd', 'e', 'f' };
        CharBuffer b = CharBuffer.wrap(a);
        b.position(4);
        b.compact();
        //@ check !(a[0] == 'e' & a[1] == 'f');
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
}
