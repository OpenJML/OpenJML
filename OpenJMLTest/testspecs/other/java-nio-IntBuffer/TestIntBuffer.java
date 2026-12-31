import java.nio.*;

public class TestIntBuffer {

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
        compareSelf(IntBuffer.allocate(2));
        badWrap(new int[2], 1, 2);
        badSlice(IntBuffer.allocate(2), 1, 2);
        putItself(IntBuffer.allocate(2));
        compactReadOnly(IntBuffer.allocate(2));
        System.out.println("DONE");
    }

    public static void allocate() {
        IntBuffer b = IntBuffer.allocate(4);
        //@ check b.position() == 0 & b.limit() == 4 & b.capacity() == 4;
        //@ check b.hasArray() & !b.isReadOnly() & !b.isDirect();
    }

    public static void badAllocate() {
        boolean thrown = false;
        try { IntBuffer.allocate(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrap() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.wrap(a, 2, 3);
        //@ check b.position() == 2 & b.limit() == 5 & b.capacity() == 6;
        int[] h = b.array();
        //@ check h == a;
    }

    public static void views() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.wrap(a);
        b.position(2);
        IntBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check s.position() == 0 & s.capacity() == 4;
        //@ check d.position() == 2 & d.capacity() == 6;
        //@ check t.position() == 0 & t.capacity() == 3;
        int x = s.get(), y = t.get(1);
        //@ check x == 3 & y == 3;
    }

    public static void readOnly() {
        IntBuffer b = IntBuffer.allocate(4).asReadOnlyBuffer();
        //@ check b.isReadOnly() & !b.hasArray();
        boolean thrown = false;
        try { b.put(1); } catch (ReadOnlyBufferException e) { thrown = true; }
        //@ check thrown;
    }

    public static void getPut() {
        IntBuffer b = IntBuffer.allocate(4);
        b.put(5).put(3, 6);
        //@ check b.position() == 1;
        int x = b.get(0), y = b.get(3);
        //@ check x == 5 & y == 6;
        b.flip();
        //@ check b.position() == 0 & b.limit() == 1;
        int z = b.get();
        //@ check z == 5;
    }

    public static void ends() {
        IntBuffer b = IntBuffer.allocate(1);
        b.put(1);
        boolean thrown = false;
        try { b.put(1); } catch (BufferOverflowException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { b.get(); } catch (BufferUnderflowException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { b.get(1); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void getArray() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.wrap(a);
        int[] d = new int[3];
        b.position(1);
        b.get(d, 1, 2);
        //@ check d[1] == 2 & d[2] == 3 & b.position() == 3;
        b.get(4, d, 0, 1);
        //@ check d[0] == 5 & d[1] == 2 & b.position() == 3;
        b.get(d);
        //@ check d[2] == 6 & b.position() == 6;
    }

    public static void putArray() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.allocate(8);
        b.put(a, 2, 3);
        int x = b.get(1);
        //@ check x == 4 & b.position() == 3;
        b.put(6, a, 0, 2);
        x = b.get(7);
        //@ check x == 2 & b.position() == 3;
    }

    public static void putBuffer() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.allocate(8), c = IntBuffer.wrap(a);
        c.position(4);
        b.put(c);
        int x = b.get(1);
        //@ check x == 6 & b.position() == 2 & c.position() == 6;
        b.put(5, c, 1, 2);
        x = b.get(6);
        //@ check x == 3 & b.position() == 2;
    }

    public static void compact() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.wrap(a);
        b.position(4);
        b.compact();
        //@ check b.position() == 2 & b.limit() == 6;
        //@ check a[0] == 5 & a[1] == 6;
    }

    public static void compare() {
        IntBuffer b = IntBuffer.allocate(2), c = IntBuffer.allocate(3);
        boolean e = b.equals(b), f = b.equals(null);
        //@ check e & !f;
        int m = b.mismatch(c), k = b.compareTo(c), h = b.hashCode();
        //@ check -1 <= m <= 3;
        String s = b.toString();
        java.nio.ByteOrder o = b.order();
    }

    public static void wrong_allocate_1() {
        IntBuffer b = IntBuffer.allocate(4);
        //@ check !(b.position() == 0 & b.limit() == 4 & b.capacity() == 4);
    }

    public static void wrong_allocate_2() {
        IntBuffer b = IntBuffer.allocate(4);
        //@ check !(b.hasArray() & !b.isReadOnly() & !b.isDirect());
    }

    public static void wrong_badAllocate() {
        boolean thrown = false;
        try { IntBuffer.allocate(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_wrap_1() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.wrap(a, 2, 3);
        //@ check !(b.position() == 2 & b.limit() == 5 & b.capacity() == 6);
    }

    public static void wrong_wrap_2() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.wrap(a, 2, 3);
        int[] h = b.array();
        //@ check h != a;
    }

    public static void wrong_views_1() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.wrap(a);
        b.position(2);
        IntBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check !(s.position() == 0 & s.capacity() == 4);
    }

    public static void wrong_views_2() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.wrap(a);
        b.position(2);
        IntBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check !(d.position() == 2 & d.capacity() == 6);
    }

    public static void wrong_views_3() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.wrap(a);
        b.position(2);
        IntBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check !(t.position() == 0 & t.capacity() == 3);
    }

    public static void wrong_views_4() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.wrap(a);
        b.position(2);
        IntBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        int x = s.get(), y = t.get(1);
        //@ check !(x == 3 & y == 3);
    }

    public static void wrong_readOnly_1() {
        IntBuffer b = IntBuffer.allocate(4).asReadOnlyBuffer();
        //@ check !(b.isReadOnly() & !b.hasArray());
    }

    public static void wrong_readOnly_2() {
        IntBuffer b = IntBuffer.allocate(4).asReadOnlyBuffer();
        boolean thrown = false;
        try { b.put(1); } catch (ReadOnlyBufferException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_getPut_1() {
        IntBuffer b = IntBuffer.allocate(4);
        b.put(5).put(3, 6);
        //@ check b.position() != 1;
    }

    public static void wrong_getPut_2() {
        IntBuffer b = IntBuffer.allocate(4);
        b.put(5).put(3, 6);
        int x = b.get(0), y = b.get(3);
        //@ check !(x == 5 & y == 6);
    }

    public static void wrong_getPut_3() {
        IntBuffer b = IntBuffer.allocate(4);
        b.put(5).put(3, 6);
        int x = b.get(0), y = b.get(3);
        b.flip();
        //@ check !(b.position() == 0 & b.limit() == 1);
    }

    public static void wrong_getPut_4() {
        IntBuffer b = IntBuffer.allocate(4);
        b.put(5).put(3, 6);
        int x = b.get(0), y = b.get(3);
        b.flip();
        int z = b.get();
        //@ check z != 5;
    }

    public static void wrong_ends_1() {
        IntBuffer b = IntBuffer.allocate(1);
        b.put(1);
        boolean thrown = false;
        try { b.put(1); } catch (BufferOverflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_ends_2() {
        IntBuffer b = IntBuffer.allocate(1);
        b.put(1);
        boolean thrown = false;
        try { b.put(1); } catch (BufferOverflowException e) { thrown = true; }
        thrown = false;
        try { b.get(); } catch (BufferUnderflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_ends_3() {
        IntBuffer b = IntBuffer.allocate(1);
        b.put(1);
        boolean thrown = false;
        try { b.put(1); } catch (BufferOverflowException e) { thrown = true; }
        thrown = false;
        try { b.get(); } catch (BufferUnderflowException e) { thrown = true; }
        thrown = false;
        try { b.get(1); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_getArray_1() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.wrap(a);
        int[] d = new int[3];
        b.position(1);
        b.get(d, 1, 2);
        //@ check !(d[1] == 2 & d[2] == 3 & b.position() == 3);
    }

    public static void wrong_getArray_2() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.wrap(a);
        int[] d = new int[3];
        b.position(1);
        b.get(d, 1, 2);
        b.get(4, d, 0, 1);
        //@ check !(d[0] == 5 & d[1] == 2 & b.position() == 3);
    }

    public static void wrong_getArray_3() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.wrap(a);
        int[] d = new int[3];
        b.position(1);
        b.get(d, 1, 2);
        b.get(4, d, 0, 1);
        b.get(d);
        //@ check !(d[2] == 6 & b.position() == 6);
    }

    public static void wrong_putArray_1() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.allocate(8);
        b.put(a, 2, 3);
        int x = b.get(1);
        //@ check !(x == 4 & b.position() == 3);
    }

    public static void wrong_putArray_2() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.allocate(8);
        b.put(a, 2, 3);
        int x = b.get(1);
        b.put(6, a, 0, 2);
        x = b.get(7);
        //@ check !(x == 2 & b.position() == 3);
    }

    public static void wrong_putBuffer_1() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.allocate(8), c = IntBuffer.wrap(a);
        c.position(4);
        b.put(c);
        int x = b.get(1);
        //@ check !(x == 6 & b.position() == 2 & c.position() == 6);
    }

    public static void wrong_putBuffer_2() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.allocate(8), c = IntBuffer.wrap(a);
        c.position(4);
        b.put(c);
        int x = b.get(1);
        b.put(5, c, 1, 2);
        x = b.get(6);
        //@ check !(x == 3 & b.position() == 2);
    }

    public static void wrong_compact_1() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.wrap(a);
        b.position(4);
        b.compact();
        //@ check !(b.position() == 2 & b.limit() == 6);
    }

    public static void wrong_compact_2() {
        int[] a = new int[]{ 1, 2, 3, 4, 5, 6 };
        IntBuffer b = IntBuffer.wrap(a);
        b.position(4);
        b.compact();
        //@ check !(a[0] == 5 & a[1] == 6);
    }

    public static void wrong_compare_1() {
        IntBuffer b = IntBuffer.allocate(2), c = IntBuffer.allocate(3);
        boolean e = b.equals(b), f = b.equals(null);
        //@ check !(e & !f);
    }

    public static void wrong_compare_2() {
        IntBuffer b = IntBuffer.allocate(2), c = IntBuffer.allocate(3);
        boolean e = b.equals(b), f = b.equals(null);
        int m = b.mismatch(c), k = b.compareTo(c), h = b.hashCode();
        //@ check !(-1 <= m <= 3);
    }

    public static void compareSelf(IntBuffer b) {
        int i = b.compareTo(b);
        //@ check i == 0;
    }

    public static void badWrap(int[] a, int o, int n) {
        if (o >= 0 && n >= 0 && n <= a.length - o) return;
        boolean t = false;
        try { IntBuffer b = IntBuffer.wrap(a, o, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void badSlice(IntBuffer b, int i, int n) {
        if (i >= 0 && n >= 0 && n <= b.limit() - i) return;
        boolean t = false;
        try { IntBuffer c = b.slice(i, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void putItself(IntBuffer b) {
        if (b.isReadOnly()) return;
        boolean t = false;
        try { b.put(b); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void compactReadOnly(IntBuffer b) {
        IntBuffer c = b.asReadOnlyBuffer();
        boolean t = false;
        try { c.compact(); } catch (ReadOnlyBufferException e) { t = true; }
        //@ check t;
    }
}
