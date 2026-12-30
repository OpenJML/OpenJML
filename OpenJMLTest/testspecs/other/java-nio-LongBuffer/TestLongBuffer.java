import java.nio.*;

public class TestLongBuffer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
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
        putArray();
        putBuffer();
        compact();
        compare();
        wrong_compare_1();
        wrong_compare_2();
        compareSelf(LongBuffer.allocate(2));
        badWrap(new long[2], 1, 2);
        badSlice(LongBuffer.allocate(2), 1, 2);
        putItself(LongBuffer.allocate(2));
        compactReadOnly(LongBuffer.allocate(2));
        System.out.println("DONE");
    }

    public static void allocate() {
        LongBuffer b = LongBuffer.allocate(4);
        //@ check b.position() == 0 & b.limit() == 4 & b.capacity() == 4;
        //@ check b.hasArray() & !b.isReadOnly() & !b.isDirect();
    }

    public static void badAllocate() {
        boolean thrown = false;
        try { LongBuffer.allocate(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrap() {
        long[] a = new long[]{ 1L, 2L, 3L, 4L, 5L, 6L };
        LongBuffer b = LongBuffer.wrap(a, 2, 3);
        //@ check b.position() == 2 & b.limit() == 5 & b.capacity() == 6;
        long[] h = b.array();
        //@ check h == a;
    }

    public static void views() {
        long[] a = new long[]{ 1L, 2L, 3L, 4L, 5L, 6L };
        LongBuffer b = LongBuffer.wrap(a);
        b.position(2);
        LongBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check s.position() == 0 & s.capacity() == 4;
        //@ check d.position() == 2 & d.capacity() == 6;
        //@ check t.position() == 0 & t.capacity() == 3;
        long x = s.get(), y = t.get(1);
        //@ check x == 3L & y == 3L;
    }

    public static void readOnly() {
        LongBuffer b = LongBuffer.allocate(4).asReadOnlyBuffer();
        //@ check b.isReadOnly() & !b.hasArray();
        boolean thrown = false;
        try { b.put(1L); } catch (ReadOnlyBufferException e) { thrown = true; }
        //@ check thrown;
    }

    public static void getPut() {
        LongBuffer b = LongBuffer.allocate(4);
        b.put(5L).put(3, 6L);
        //@ check b.position() == 1;
        long x = b.get(0), y = b.get(3);
        //@ check x == 5L & y == 6L;
        b.flip();
        //@ check b.position() == 0 & b.limit() == 1;
        long z = b.get();
        //@ check z == 5L;
    }

    public static void ends() {
        LongBuffer b = LongBuffer.allocate(1);
        b.put(1L);
        boolean thrown = false;
        try { b.put(1L); } catch (BufferOverflowException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { b.get(); } catch (BufferUnderflowException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { b.get(1); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void getArray() {
        long[] a = new long[]{ 1L, 2L, 3L, 4L, 5L, 6L };
        LongBuffer b = LongBuffer.wrap(a);
        long[] d = new long[3];
        b.position(1);
        b.get(d, 1, 2);
        //@ check d[1] == 2L & d[2] == 3L & b.position() == 3;
        b.get(4, d, 0, 1);
        //@ check d[0] == 5L & d[1] == 2L & b.position() == 3;
        b.get(d);
        //@ check d[2] == 6L & b.position() == 6;
    }

    public static void putArray() {
        long[] a = new long[]{ 1L, 2L, 3L, 4L, 5L, 6L };
        LongBuffer b = LongBuffer.allocate(8);
        b.put(a, 2, 3);
        long x = b.get(1);
        //@ check x == 4L & b.position() == 3;
        b.put(6, a, 0, 2);
        x = b.get(7);
        //@ check x == 2L & b.position() == 3;
    }

    public static void putBuffer() {
        long[] a = new long[]{ 1L, 2L, 3L, 4L, 5L, 6L };
        LongBuffer b = LongBuffer.allocate(8), c = LongBuffer.wrap(a);
        c.position(4);
        b.put(c);
        long x = b.get(1);
        //@ check x == 6L & b.position() == 2 & c.position() == 6;
        b.put(5, c, 1, 2);
        x = b.get(6);
        //@ check x == 3L & b.position() == 2;
    }

    public static void compact() {
        long[] a = new long[]{ 1L, 2L, 3L, 4L, 5L, 6L };
        LongBuffer b = LongBuffer.wrap(a);
        b.position(4);
        b.compact();
        //@ check b.position() == 2 & b.limit() == 6;
        //@ check a[0] == 5L & a[1] == 6L;
    }

    public static void compare() {
        LongBuffer b = LongBuffer.allocate(2), c = LongBuffer.allocate(3);
        boolean e = b.equals(b), f = b.equals(null);
        //@ check e & !f;
        int m = b.mismatch(c), k = b.compareTo(c), h = b.hashCode();
        //@ check -1 <= m <= 3;
        String s = b.toString();
        java.nio.ByteOrder o = b.order();
    }

    public static void wrong_allocate_1() {
        LongBuffer b = LongBuffer.allocate(4);
        //@ check !(b.position() == 0 & b.limit() == 4 & b.capacity() == 4);
    }

    public static void wrong_allocate_2() {
        LongBuffer b = LongBuffer.allocate(4);
        //@ check !(b.hasArray() & !b.isReadOnly() & !b.isDirect());
    }

    public static void wrong_badAllocate() {
        boolean thrown = false;
        try { LongBuffer.allocate(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_wrap_1() {
        long[] a = new long[]{ 1L, 2L, 3L, 4L, 5L, 6L };
        LongBuffer b = LongBuffer.wrap(a, 2, 3);
        //@ check !(b.position() == 2 & b.limit() == 5 & b.capacity() == 6);
    }

    public static void wrong_wrap_2() {
        long[] a = new long[]{ 1L, 2L, 3L, 4L, 5L, 6L };
        LongBuffer b = LongBuffer.wrap(a, 2, 3);
        long[] h = b.array();
        //@ check h != a;
    }

    public static void wrong_views_1() {
        long[] a = new long[]{ 1L, 2L, 3L, 4L, 5L, 6L };
        LongBuffer b = LongBuffer.wrap(a);
        b.position(2);
        LongBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check !(s.position() == 0 & s.capacity() == 4);
    }

    public static void wrong_views_2() {
        long[] a = new long[]{ 1L, 2L, 3L, 4L, 5L, 6L };
        LongBuffer b = LongBuffer.wrap(a);
        b.position(2);
        LongBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check !(d.position() == 2 & d.capacity() == 6);
    }

    public static void wrong_views_3() {
        long[] a = new long[]{ 1L, 2L, 3L, 4L, 5L, 6L };
        LongBuffer b = LongBuffer.wrap(a);
        b.position(2);
        LongBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check !(t.position() == 0 & t.capacity() == 3);
    }

    public static void wrong_views_4() {
        long[] a = new long[]{ 1L, 2L, 3L, 4L, 5L, 6L };
        LongBuffer b = LongBuffer.wrap(a);
        b.position(2);
        LongBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        long x = s.get(), y = t.get(1);
        //@ check !(x == 3L & y == 3L);
    }

    public static void wrong_readOnly_1() {
        LongBuffer b = LongBuffer.allocate(4).asReadOnlyBuffer();
        //@ check !(b.isReadOnly() & !b.hasArray());
    }

    public static void wrong_readOnly_2() {
        LongBuffer b = LongBuffer.allocate(4).asReadOnlyBuffer();
        boolean thrown = false;
        try { b.put(1L); } catch (ReadOnlyBufferException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_getPut_1() {
        LongBuffer b = LongBuffer.allocate(4);
        b.put(5L).put(3, 6L);
        //@ check b.position() != 1;
    }

    public static void wrong_getPut_2() {
        LongBuffer b = LongBuffer.allocate(4);
        b.put(5L).put(3, 6L);
        long x = b.get(0), y = b.get(3);
        //@ check !(x == 5L & y == 6L);
    }

    public static void wrong_getPut_3() {
        LongBuffer b = LongBuffer.allocate(4);
        b.put(5L).put(3, 6L);
        long x = b.get(0), y = b.get(3);
        b.flip();
        //@ check !(b.position() == 0 & b.limit() == 1);
    }

    public static void wrong_getPut_4() {
        LongBuffer b = LongBuffer.allocate(4);
        b.put(5L).put(3, 6L);
        long x = b.get(0), y = b.get(3);
        b.flip();
        long z = b.get();
        //@ check z != 5L;
    }

    public static void wrong_ends_1() {
        LongBuffer b = LongBuffer.allocate(1);
        b.put(1L);
        boolean thrown = false;
        try { b.put(1L); } catch (BufferOverflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_ends_2() {
        LongBuffer b = LongBuffer.allocate(1);
        b.put(1L);
        boolean thrown = false;
        try { b.put(1L); } catch (BufferOverflowException e) { thrown = true; }
        thrown = false;
        try { b.get(); } catch (BufferUnderflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_ends_3() {
        LongBuffer b = LongBuffer.allocate(1);
        b.put(1L);
        boolean thrown = false;
        try { b.put(1L); } catch (BufferOverflowException e) { thrown = true; }
        thrown = false;
        try { b.get(); } catch (BufferUnderflowException e) { thrown = true; }
        thrown = false;
        try { b.get(1); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_compare_1() {
        LongBuffer b = LongBuffer.allocate(2), c = LongBuffer.allocate(3);
        boolean e = b.equals(b), f = b.equals(null);
        //@ check !(e & !f);
    }

    public static void wrong_compare_2() {
        LongBuffer b = LongBuffer.allocate(2), c = LongBuffer.allocate(3);
        boolean e = b.equals(b), f = b.equals(null);
        int m = b.mismatch(c), k = b.compareTo(c), h = b.hashCode();
        //@ check !(-1 <= m <= 3);
    }

    public static void compareSelf(LongBuffer b) {
        int i = b.compareTo(b);
        //@ check i == 0;
    }

    public static void badWrap(long[] a, int o, int n) {
        if (o >= 0 && n >= 0 && n <= a.length - o) return;
        boolean t = false;
        try { LongBuffer b = LongBuffer.wrap(a, o, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void badSlice(LongBuffer b, int i, int n) {
        if (i >= 0 && n >= 0 && n <= b.limit() - i) return;
        boolean t = false;
        try { LongBuffer c = b.slice(i, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void putItself(LongBuffer b) {
        if (b.isReadOnly()) return;
        boolean t = false;
        try { b.put(b); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void compactReadOnly(LongBuffer b) {
        LongBuffer c = b.asReadOnlyBuffer();
        boolean t = false;
        try { c.compact(); } catch (ReadOnlyBufferException e) { t = true; }
        //@ check t;
    }
}
