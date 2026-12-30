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
        compareSelf(CharBuffer.allocate(2));
        badWrap(new char[2], 1, 2);
        badSlice(CharBuffer.allocate(2), 1, 2);
        putItself(CharBuffer.allocate(2));
        compactReadOnly(CharBuffer.allocate(2));
        badText(CharBuffer.wrap("ab"), 3);
        badCharAt(CharBuffer.wrap("ab"), 2);
        badWrapText("ab", 1, 3);
        badAppend(CharBuffer.allocate(12), "ab");
        appendReadOnly(CharBuffer.allocate(12), "ab");
        readItself(CharBuffer.allocate(5));
        readIntoReadOnly(CharBuffer.allocate(5), CharBuffer.allocate(5));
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

    public static void compareSelf(CharBuffer b) throws java.io.IOException {
        int i = b.compareTo(b);
        //@ check i == 0;
    }

    public static void badWrap(char[] a, int o, int n) throws java.io.IOException {
        if (o >= 0 && n >= 0 && n <= a.length - o) return;
        boolean t = false;
        try { CharBuffer b = CharBuffer.wrap(a, o, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void badSlice(CharBuffer b, int i, int n) throws java.io.IOException {
        if (i >= 0 && n >= 0 && n <= b.limit() - i) return;
        boolean t = false;
        try { CharBuffer c = b.slice(i, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void putItself(CharBuffer b) throws java.io.IOException {
        if (b.isReadOnly()) return;
        boolean t = false;
        try { b.put(b); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void compactReadOnly(CharBuffer b) throws java.io.IOException {
        CharBuffer c = b.asReadOnlyBuffer();
        boolean t = false;
        try { c.compact(); } catch (ReadOnlyBufferException e) { t = true; }
        //@ check t;
    }

    public static void badText(CharBuffer b, int j) throws java.io.IOException {
        if (j <= b.remaining()) return;
        boolean t = false;
        try { CharBuffer s = b.subSequence(0, j); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void badCharAt(CharBuffer b, int i) throws java.io.IOException {
        if (0 <= i && i < b.length()) return;
        boolean t = false;
        try { char c = b.charAt(i); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void badWrapText(String s, int i, int j) throws java.io.IOException {
        if (0 <= i && i <= j && j <= s.length()) return;
        boolean t = false;
        try { CharBuffer b = CharBuffer.wrap(s, i, j); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void badAppend(CharBuffer b, String s) throws java.io.IOException {
        if (s.length() != 2 || b.remaining() < 10 || b.isReadOnly()) return;
        boolean t = false;
        try { b.append(s, 1, 3); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void appendReadOnly(CharBuffer b, String s) throws java.io.IOException {
        if (s.length() != 2 || b.remaining() < 10) return;
        CharBuffer c = b.asReadOnlyBuffer();
        boolean t0 = false;
        try { c.append(s); } catch (ReadOnlyBufferException e) { t0 = true; }
        boolean t1 = false;
        try { c.append(s, 0, 0); } catch (ReadOnlyBufferException e) { t1 = true; }
        boolean t2 = false;
        try { c.append('x'); } catch (ReadOnlyBufferException e) { t2 = true; }
        //@ check t0 & t1 & t2;
    }

    public static void readItself(CharBuffer b) throws java.io.IOException {
        //-RAC@ assume !b.isReadOnly() & b.remaining() > 0;
        boolean t = false;
        try { int n = b.read(b); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void readIntoReadOnly(CharBuffer b, CharBuffer c) throws java.io.IOException {
        CharBuffer d = c.asReadOnlyBuffer();
        //-RAC@ assume b.remaining() > 0 & d.remaining() > 0;
        boolean t = false;
        try { int n = b.read(d); } catch (ReadOnlyBufferException e) { t = true; }
        //@ check t;
    }
}
