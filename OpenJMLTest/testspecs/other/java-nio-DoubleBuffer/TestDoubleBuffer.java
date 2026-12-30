import java.nio.*;

public class TestDoubleBuffer {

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
        compareSelf(DoubleBuffer.allocate(2));
        badWrap(new double[2], 1, 2);
        badSlice(DoubleBuffer.allocate(2), 1, 2);
        putItself(DoubleBuffer.allocate(2));
        compactReadOnly(DoubleBuffer.allocate(2));
        System.out.println("DONE");
    }

    public static void allocate() {
        DoubleBuffer b = DoubleBuffer.allocate(4);
        //@ check b.position() == 0 & b.limit() == 4 & b.capacity() == 4;
        //@ check b.hasArray() & !b.isReadOnly() & !b.isDirect();
    }

    public static void badAllocate() {
        boolean thrown = false;
        try { DoubleBuffer.allocate(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrap() {
        double[] a = new double[]{ 1.5, 2.5, 3.5, 4.5, 5.5, 6.5 };
        DoubleBuffer b = DoubleBuffer.wrap(a, 2, 3);
        //@ check b.position() == 2 & b.limit() == 5 & b.capacity() == 6;
        double[] h = b.array();
        //@ check h == a;
    }

    public static void views() {
        double[] a = new double[]{ 1.5, 2.5, 3.5, 4.5, 5.5, 6.5 };
        DoubleBuffer b = DoubleBuffer.wrap(a);
        b.position(2);
        DoubleBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check s.position() == 0 & s.capacity() == 4;
        //@ check d.position() == 2 & d.capacity() == 6;
        //@ check t.position() == 0 & t.capacity() == 3;
        double x = s.get(), y = t.get(1);
        //@ check x == 3.5 & y == 3.5;
    }

    public static void readOnly() {
        DoubleBuffer b = DoubleBuffer.allocate(4).asReadOnlyBuffer();
        //@ check b.isReadOnly() & !b.hasArray();
        boolean thrown = false;
        try { b.put(1.5); } catch (ReadOnlyBufferException e) { thrown = true; }
        //@ check thrown;
    }

    public static void getPut() {
        DoubleBuffer b = DoubleBuffer.allocate(4);
        b.put(5.5).put(3, 6.5);
        //@ check b.position() == 1;
        double x = b.get(0), y = b.get(3);
        //@ check x == 5.5 & y == 6.5;
        b.flip();
        //@ check b.position() == 0 & b.limit() == 1;
        double z = b.get();
        //@ check z == 5.5;
    }

    public static void ends() {
        DoubleBuffer b = DoubleBuffer.allocate(1);
        b.put(1.5);
        boolean thrown = false;
        try { b.put(1.5); } catch (BufferOverflowException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { b.get(); } catch (BufferUnderflowException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { b.get(1); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void getArray() {
        double[] a = new double[]{ 1.5, 2.5, 3.5, 4.5, 5.5, 6.5 };
        DoubleBuffer b = DoubleBuffer.wrap(a);
        double[] d = new double[3];
        b.position(1);
        b.get(d, 1, 2);
        //@ check d[1] == 2.5 & d[2] == 3.5 & b.position() == 3;
        b.get(4, d, 0, 1);
        //@ check d[0] == 5.5 & d[1] == 2.5 & b.position() == 3;
        b.get(d);
        //@ check d[2] == 6.5 & b.position() == 6;
    }

    public static void putArray() {
        double[] a = new double[]{ 1.5, 2.5, 3.5, 4.5, 5.5, 6.5 };
        DoubleBuffer b = DoubleBuffer.allocate(8);
        b.put(a, 2, 3);
        double x = b.get(1);
        //@ check x == 4.5 & b.position() == 3;
        b.put(6, a, 0, 2);
        x = b.get(7);
        //@ check x == 2.5 & b.position() == 3;
    }

    public static void putBuffer() {
        double[] a = new double[]{ 1.5, 2.5, 3.5, 4.5, 5.5, 6.5 };
        DoubleBuffer b = DoubleBuffer.allocate(8), c = DoubleBuffer.wrap(a);
        c.position(4);
        b.put(c);
        double x = b.get(1);
        //@ check x == 6.5 & b.position() == 2 & c.position() == 6;
        b.put(5, c, 1, 2);
        x = b.get(6);
        //@ check x == 3.5 & b.position() == 2;
    }

    public static void compact() {
        double[] a = new double[]{ 1.5, 2.5, 3.5, 4.5, 5.5, 6.5 };
        DoubleBuffer b = DoubleBuffer.wrap(a);
        b.position(4);
        b.compact();
        //@ check b.position() == 2 & b.limit() == 6;
        //@ check a[0] == 5.5 & a[1] == 6.5;
    }

    public static void compare() {
        DoubleBuffer b = DoubleBuffer.allocate(2), c = DoubleBuffer.allocate(3);
        boolean e = b.equals(b), f = b.equals(null);
        //@ check e & !f;
        int m = b.mismatch(c), k = b.compareTo(c), h = b.hashCode();
        //@ check -1 <= m <= 3;
        String s = b.toString();
        java.nio.ByteOrder o = b.order();
    }

    public static void wrong_allocate_1() {
        DoubleBuffer b = DoubleBuffer.allocate(4);
        //@ check !(b.position() == 0 & b.limit() == 4 & b.capacity() == 4);
    }

    public static void wrong_allocate_2() {
        DoubleBuffer b = DoubleBuffer.allocate(4);
        //@ check !(b.hasArray() & !b.isReadOnly() & !b.isDirect());
    }

    public static void wrong_badAllocate() {
        boolean thrown = false;
        try { DoubleBuffer.allocate(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_wrap_1() {
        double[] a = new double[]{ 1.5, 2.5, 3.5, 4.5, 5.5, 6.5 };
        DoubleBuffer b = DoubleBuffer.wrap(a, 2, 3);
        //@ check !(b.position() == 2 & b.limit() == 5 & b.capacity() == 6);
    }

    public static void wrong_wrap_2() {
        double[] a = new double[]{ 1.5, 2.5, 3.5, 4.5, 5.5, 6.5 };
        DoubleBuffer b = DoubleBuffer.wrap(a, 2, 3);
        double[] h = b.array();
        //@ check h != a;
    }

    public static void wrong_views_1() {
        double[] a = new double[]{ 1.5, 2.5, 3.5, 4.5, 5.5, 6.5 };
        DoubleBuffer b = DoubleBuffer.wrap(a);
        b.position(2);
        DoubleBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check !(s.position() == 0 & s.capacity() == 4);
    }

    public static void wrong_views_2() {
        double[] a = new double[]{ 1.5, 2.5, 3.5, 4.5, 5.5, 6.5 };
        DoubleBuffer b = DoubleBuffer.wrap(a);
        b.position(2);
        DoubleBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check !(d.position() == 2 & d.capacity() == 6);
    }

    public static void wrong_views_3() {
        double[] a = new double[]{ 1.5, 2.5, 3.5, 4.5, 5.5, 6.5 };
        DoubleBuffer b = DoubleBuffer.wrap(a);
        b.position(2);
        DoubleBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        //@ check !(t.position() == 0 & t.capacity() == 3);
    }

    public static void wrong_views_4() {
        double[] a = new double[]{ 1.5, 2.5, 3.5, 4.5, 5.5, 6.5 };
        DoubleBuffer b = DoubleBuffer.wrap(a);
        b.position(2);
        DoubleBuffer s = b.slice(), d = b.duplicate(), t = b.slice(1, 3);
        double x = s.get(), y = t.get(1);
        //@ check !(x == 3.5 & y == 3.5);
    }

    public static void wrong_readOnly_1() {
        DoubleBuffer b = DoubleBuffer.allocate(4).asReadOnlyBuffer();
        //@ check !(b.isReadOnly() & !b.hasArray());
    }

    public static void wrong_readOnly_2() {
        DoubleBuffer b = DoubleBuffer.allocate(4).asReadOnlyBuffer();
        boolean thrown = false;
        try { b.put(1.5); } catch (ReadOnlyBufferException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_getPut_1() {
        DoubleBuffer b = DoubleBuffer.allocate(4);
        b.put(5.5).put(3, 6.5);
        //@ check b.position() != 1;
    }

    public static void wrong_getPut_2() {
        DoubleBuffer b = DoubleBuffer.allocate(4);
        b.put(5.5).put(3, 6.5);
        double x = b.get(0), y = b.get(3);
        //@ check !(x == 5.5 & y == 6.5);
    }

    public static void wrong_getPut_3() {
        DoubleBuffer b = DoubleBuffer.allocate(4);
        b.put(5.5).put(3, 6.5);
        double x = b.get(0), y = b.get(3);
        b.flip();
        //@ check !(b.position() == 0 & b.limit() == 1);
    }

    public static void wrong_getPut_4() {
        DoubleBuffer b = DoubleBuffer.allocate(4);
        b.put(5.5).put(3, 6.5);
        double x = b.get(0), y = b.get(3);
        b.flip();
        double z = b.get();
        //@ check z != 5.5;
    }

    public static void wrong_ends_1() {
        DoubleBuffer b = DoubleBuffer.allocate(1);
        b.put(1.5);
        boolean thrown = false;
        try { b.put(1.5); } catch (BufferOverflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_ends_2() {
        DoubleBuffer b = DoubleBuffer.allocate(1);
        b.put(1.5);
        boolean thrown = false;
        try { b.put(1.5); } catch (BufferOverflowException e) { thrown = true; }
        thrown = false;
        try { b.get(); } catch (BufferUnderflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_ends_3() {
        DoubleBuffer b = DoubleBuffer.allocate(1);
        b.put(1.5);
        boolean thrown = false;
        try { b.put(1.5); } catch (BufferOverflowException e) { thrown = true; }
        thrown = false;
        try { b.get(); } catch (BufferUnderflowException e) { thrown = true; }
        thrown = false;
        try { b.get(1); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_compare_1() {
        DoubleBuffer b = DoubleBuffer.allocate(2), c = DoubleBuffer.allocate(3);
        boolean e = b.equals(b), f = b.equals(null);
        //@ check !(e & !f);
    }

    public static void wrong_compare_2() {
        DoubleBuffer b = DoubleBuffer.allocate(2), c = DoubleBuffer.allocate(3);
        boolean e = b.equals(b), f = b.equals(null);
        int m = b.mismatch(c), k = b.compareTo(c), h = b.hashCode();
        //@ check !(-1 <= m <= 3);
    }

    public static void compareSelf(DoubleBuffer b) {
        int i = b.compareTo(b);
        //@ check i == 0;
    }

    public static void badWrap(double[] a, int o, int n) {
        if (o >= 0 && n >= 0 && n <= a.length - o) return;
        boolean t = false;
        try { DoubleBuffer b = DoubleBuffer.wrap(a, o, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void badSlice(DoubleBuffer b, int i, int n) {
        if (i >= 0 && n >= 0 && n <= b.limit() - i) return;
        boolean t = false;
        try { DoubleBuffer c = b.slice(i, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void putItself(DoubleBuffer b) {
        if (b.isReadOnly()) return;
        boolean t = false;
        try { b.put(b); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void compactReadOnly(DoubleBuffer b) {
        DoubleBuffer c = b.asReadOnlyBuffer();
        boolean t = false;
        try { c.compact(); } catch (ReadOnlyBufferException e) { t = true; }
        //@ check t;
    }
}
