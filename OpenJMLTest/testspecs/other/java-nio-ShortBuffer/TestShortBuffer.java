import java.nio.*;

public class TestShortBuffer {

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
        compareSelf(ShortBuffer.allocate(2));
        badWrap(new short[2], 1, 2);
        badSlice(ShortBuffer.allocate(2), 1, 2);
        putItself(ShortBuffer.allocate(2));
        compactReadOnly(ShortBuffer.allocate(2));
        System.out.println("DONE");
    }

    public static void allocate() {
        ShortBuffer b = ShortBuffer.allocate(4);
        //@ check b.position() == 0 & b.limit() == 4 & b.capacity() == 4;
        //@ check b.hasArray() & !b.isReadOnly() & !b.isDirect();
    }

    public static void badAllocate() {
        boolean thrown = false;
        try { ShortBuffer.allocate(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrap() {
        short[] a = new short[]{ (short)1, (short)2, (short)3, (short)4, (short)5, (short)6 };
        ShortBuffer b = ShortBuffer.wrap(a, 2, 3);
        //@ check b.position() == 2 & b.limit() == 5 & b.capacity() == 6;
        short[] h = b.array();
        //@ check h == a;
    }

    public static void views() {
        short[] a = new short[]{ (short)1, (short)2, (short)3, (short)4, (short)5, (short)6 };
        ShortBuffer b = ShortBuffer.wrap(a);
        b.position(2);
        ShortBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check s.position() == 0 & s.capacity() == 4;
        //@ check d.position() == 2 & d.capacity() == 6;
        //@ check t.position() == 0 & t.capacity() == 3;
        short x = s.get(), y = t.get(1);
        //@ check x == (short)3 & y == (short)3;
    }

    public static void readOnly() {
        ShortBuffer b = ShortBuffer.allocate(4).asReadOnlyBuffer();
        //@ check b.isReadOnly() & !b.hasArray();
        boolean thrown = false;
        try { b.put((short)1); } catch (ReadOnlyBufferException e) { thrown = true; }
        //@ check thrown;
    }

    public static void getPut() {
        ShortBuffer b = ShortBuffer.allocate(4);
        b.put((short)5).put(3, (short)6);
        //@ check b.position() == 1;
        short x = b.get(0), y = b.get(3);
        //@ check x == (short)5 & y == (short)6;
        b.flip();
        //@ check b.position() == 0 & b.limit() == 1;
        short z = b.get();
        //@ check z == (short)5;
    }

    public static void ends() {
        ShortBuffer b = ShortBuffer.allocate(1);
        b.put((short)1);
        boolean thrown = false;
        try { b.put((short)1); } catch (BufferOverflowException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { b.get(); } catch (BufferUnderflowException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { b.get(1); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void getArray() {
        short[] a = new short[]{ (short)1, (short)2, (short)3, (short)4, (short)5, (short)6 };
        ShortBuffer b = ShortBuffer.wrap(a);
        short[] d = new short[3];
        b.position(1);
        b.get(d, 1, 2);
        //@ check d[1] == (short)2 & d[2] == (short)3 & b.position() == 3;
        b.get(4, d, 0, 1);
        //@ check d[0] == (short)5 & d[1] == (short)2 & b.position() == 3;
        b.get(d);
        //@ check d[2] == (short)6 & b.position() == 6;
    }

    public static void putArray() {
        short[] a = new short[]{ (short)1, (short)2, (short)3, (short)4, (short)5, (short)6 };
        ShortBuffer b = ShortBuffer.allocate(8);
        b.put(a, 2, 3);
        short x = b.get(1);
        //@ check x == (short)4 & b.position() == 3;
        b.put(6, a, 0, 2);
        x = b.get(7);
        //@ check x == (short)2 & b.position() == 3;
    }

    public static void putBuffer() {
        short[] a = new short[]{ (short)1, (short)2, (short)3, (short)4, (short)5, (short)6 };
        ShortBuffer b = ShortBuffer.allocate(8), c = ShortBuffer.wrap(a);
        c.position(4);
        b.put(c);
        short x = b.get(1);
        //@ check x == (short)6 & b.position() == 2 & c.position() == 6;
        b.put(5, c, 1, 2);
        x = b.get(6);
        //@ check x == (short)3 & b.position() == 2;
    }

    public static void compact() {
        short[] a = new short[]{ (short)1, (short)2, (short)3, (short)4, (short)5, (short)6 };
        ShortBuffer b = ShortBuffer.wrap(a);
        b.position(4);
        b.compact();
        //@ check b.position() == 2 & b.limit() == 6;
        //@ check a[0] == (short)5 & a[1] == (short)6;
    }

    public static void compare() {
        ShortBuffer b = ShortBuffer.allocate(2), c = ShortBuffer.allocate(3);
        boolean e = b.equals(b), f = b.equals(null);
        //@ check e & !f;
        int m = b.mismatch(c), k = b.compareTo(c), h = b.hashCode();
        //@ check -1 <= m <= 3;
        String s = b.toString();
        java.nio.ByteOrder o = b.order();
    }

    public static void wrong_allocate_1() {
        ShortBuffer b = ShortBuffer.allocate(4);
        //@ check !(b.position() == 0 & b.limit() == 4 & b.capacity() == 4);
    }

    public static void wrong_allocate_2() {
        ShortBuffer b = ShortBuffer.allocate(4);
        //@ check !(b.hasArray() & !b.isReadOnly() & !b.isDirect());
    }

    public static void wrong_badAllocate() {
        boolean thrown = false;
        try { ShortBuffer.allocate(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_wrap_1() {
        short[] a = new short[]{ (short)1, (short)2, (short)3, (short)4, (short)5, (short)6 };
        ShortBuffer b = ShortBuffer.wrap(a, 2, 3);
        //@ check !(b.position() == 2 & b.limit() == 5 & b.capacity() == 6);
    }

    public static void wrong_wrap_2() {
        short[] a = new short[]{ (short)1, (short)2, (short)3, (short)4, (short)5, (short)6 };
        ShortBuffer b = ShortBuffer.wrap(a, 2, 3);
        short[] h = b.array();
        //@ check h != a;
    }

    public static void wrong_views_1() {
        short[] a = new short[]{ (short)1, (short)2, (short)3, (short)4, (short)5, (short)6 };
        ShortBuffer b = ShortBuffer.wrap(a);
        b.position(2);
        ShortBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check !(s.position() == 0 & s.capacity() == 4);
    }

    public static void wrong_views_2() {
        short[] a = new short[]{ (short)1, (short)2, (short)3, (short)4, (short)5, (short)6 };
        ShortBuffer b = ShortBuffer.wrap(a);
        b.position(2);
        ShortBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check !(d.position() == 2 & d.capacity() == 6);
    }

    public static void wrong_views_3() {
        short[] a = new short[]{ (short)1, (short)2, (short)3, (short)4, (short)5, (short)6 };
        ShortBuffer b = ShortBuffer.wrap(a);
        b.position(2);
        ShortBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check !(t.position() == 0 & t.capacity() == 3);
    }

    public static void wrong_views_4() {
        short[] a = new short[]{ (short)1, (short)2, (short)3, (short)4, (short)5, (short)6 };
        ShortBuffer b = ShortBuffer.wrap(a);
        b.position(2);
        ShortBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        short x = s.get(), y = t.get(1);
        //@ check !(x == (short)3 & y == (short)3);
    }

    public static void wrong_readOnly_1() {
        ShortBuffer b = ShortBuffer.allocate(4).asReadOnlyBuffer();
        //@ check !(b.isReadOnly() & !b.hasArray());
    }

    public static void wrong_readOnly_2() {
        ShortBuffer b = ShortBuffer.allocate(4).asReadOnlyBuffer();
        boolean thrown = false;
        try { b.put((short)1); } catch (ReadOnlyBufferException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_getPut_1() {
        ShortBuffer b = ShortBuffer.allocate(4);
        b.put((short)5).put(3, (short)6);
        //@ check b.position() != 1;
    }

    public static void wrong_getPut_2() {
        ShortBuffer b = ShortBuffer.allocate(4);
        b.put((short)5).put(3, (short)6);
        short x = b.get(0), y = b.get(3);
        //@ check !(x == (short)5 & y == (short)6);
    }

    public static void wrong_getPut_3() {
        ShortBuffer b = ShortBuffer.allocate(4);
        b.put((short)5).put(3, (short)6);
        short x = b.get(0), y = b.get(3);
        b.flip();
        //@ check !(b.position() == 0 & b.limit() == 1);
    }

    public static void wrong_getPut_4() {
        ShortBuffer b = ShortBuffer.allocate(4);
        b.put((short)5).put(3, (short)6);
        short x = b.get(0), y = b.get(3);
        b.flip();
        short z = b.get();
        //@ check z != (short)5;
    }

    public static void wrong_ends_1() {
        ShortBuffer b = ShortBuffer.allocate(1);
        b.put((short)1);
        boolean thrown = false;
        try { b.put((short)1); } catch (BufferOverflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_ends_2() {
        ShortBuffer b = ShortBuffer.allocate(1);
        b.put((short)1);
        boolean thrown = false;
        try { b.put((short)1); } catch (BufferOverflowException e) { thrown = true; }
        thrown = false;
        try { b.get(); } catch (BufferUnderflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_ends_3() {
        ShortBuffer b = ShortBuffer.allocate(1);
        b.put((short)1);
        boolean thrown = false;
        try { b.put((short)1); } catch (BufferOverflowException e) { thrown = true; }
        thrown = false;
        try { b.get(); } catch (BufferUnderflowException e) { thrown = true; }
        thrown = false;
        try { b.get(1); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_compare_1() {
        ShortBuffer b = ShortBuffer.allocate(2), c = ShortBuffer.allocate(3);
        boolean e = b.equals(b), f = b.equals(null);
        //@ check !(e & !f);
    }

    public static void wrong_compare_2() {
        ShortBuffer b = ShortBuffer.allocate(2), c = ShortBuffer.allocate(3);
        boolean e = b.equals(b), f = b.equals(null);
        int m = b.mismatch(c), k = b.compareTo(c), h = b.hashCode();
        //@ check !(-1 <= m <= 3);
    }

    public static void compareSelf(ShortBuffer b) {
        int i = b.compareTo(b);
        //@ check i == 0;
    }

    public static void badWrap(short[] a, int o, int n) {
        if (o >= 0 && n >= 0 && n <= a.length - o) return;
        boolean t = false;
        try { ShortBuffer b = ShortBuffer.wrap(a, o, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void badSlice(ShortBuffer b, int i, int n) {
        if (i >= 0 && n >= 0 && n <= b.limit() - i) return;
        boolean t = false;
        try { ShortBuffer c = b.slice(i, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void putItself(ShortBuffer b) {
        if (b.isReadOnly()) return;
        boolean t = false;
        try { b.put(b); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void compactReadOnly(ShortBuffer b) {
        ShortBuffer c = b.asReadOnlyBuffer();
        boolean t = false;
        try { c.compact(); } catch (ReadOnlyBufferException e) { t = true; }
        //@ check t;
    }
}
