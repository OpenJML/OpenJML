import java.nio.*;

// Part of the test of java.nio.DoubleBuffer, split because of its running time
public class TestDoubleBufferOperations {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        markReset();
        wrong_markReset_1();
        wrong_markReset_2();
        limitClear();
        wrong_limitClear_1();
        wrong_limitClear_2();
        wrong_limitClear_3();
        limitAny(DoubleBuffer.allocate(6), 4);
        wrong_limitAny_1(DoubleBuffer.allocate(6), 4);
        wrong_limitAny_2(DoubleBuffer.allocate(6), 4);
        wholeArrays();
        wrong_wholeArrays_1();
        wrong_wholeArrays_2();
        wrong_wholeArrays_3();
        putGetAny(DoubleBuffer.allocate(6), 7, 3);
        wrong_putGetAny(DoubleBuffer.allocate(6), 7, 3);
        arrayOffset();
        wrong_arrayOffset_1();
        wrong_arrayOffset_2();
        badPut();
        wrong_badPut();
        badPutAt();
        wrong_badPutAt();
        badGetAt();
        wrong_badGetAt();
        noAccessibleArray();
        wrong_noAccessibleArray();
        resetUnmarked();
        wrong_resetUnmarked();
        System.out.println("DONE");
    }

    public static void markReset() {
        DoubleBuffer b = DoubleBuffer.allocate(6);
        b.position(2);
        DoubleBuffer r = b.mark();
        //@ check r == b;
        b.position(5);
        r = b.reset();
        //@ check r == b & b.position() == 2 & b.limit() == 6;
    }

    public static void limitClear() {
        DoubleBuffer b = DoubleBuffer.allocate(6);
        b.position(3);
        DoubleBuffer r = b.limit(2);
        //@ check r == b & b.position() == 2 & b.limit() == 2;
        r = b.rewind();
        //@ check r == b & b.position() == 0 & b.limit() == 2;
        b.position(1);
        r = b.clear();
        //@ check r == b & b.position() == 0 & b.limit() == 6;
    }

    public static void limitAny(DoubleBuffer b, int n) {
        if (n < 0 || n > b.capacity()) return;
        int p = b.position();
        b.limit(n);
        //@ check b.limit() == n;
        //@ check b.position() == (p > n ? n : p);
    }

    public static void wholeArrays() {
        double[] a = new double[]{1, 2, 3, 4, 5};
        DoubleBuffer b = DoubleBuffer.wrap(a);
        b.position(1);
        DoubleBuffer r = b.put(new double[]{8, 9});
        //@ check r == b & a[0] == 1 & a[1] == 8 & a[2] == 9 & a[3] == 4 & b.position() == 3;
        r = b.put(3, new double[]{6});
        //@ check r == b & b.position() == 3 & a[2] == 9 & a[3] == 6 & a[4] == 5;
        double[] d = new double[2];
        r = b.get(2, d);
        //@ check r == b & b.position() == 3 & d[0] == 9 & d[1] == 6;
    }

    public static void putGetAny(DoubleBuffer b, double x, int i) {
        if (b.isReadOnly() || i < 0 || i >= b.limit()) return;
        //@ assume x == x; // not a NaN
        b.put(i, new double[]{x});
        double[] d = new double[1];
        b.get(i, d);
        //@ check d[0] == x;
    }

    public static void arrayOffset() {
        DoubleBuffer b = DoubleBuffer.allocate(6);
        b.position(2);
        DoubleBuffer s = b.slice();
        int n = b.arrayOffset(), k = s.arrayOffset();
        //@ check n == 0;
        //@ check k == 2;
    }

    public static void badPut() {
        DoubleBuffer b = DoubleBuffer.allocate(3);
        boolean thrown = false;
        try { b.put(new double[4]); } catch (BufferOverflowException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badPutAt() {
        DoubleBuffer b = DoubleBuffer.allocate(3);
        boolean thrown = false;
        try { b.put(1, new double[3]); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badGetAt() {
        DoubleBuffer b = DoubleBuffer.allocate(3);
        boolean thrown = false;
        try { b.get(-1, new double[1]); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void noAccessibleArray() {
        DoubleBuffer b = DoubleBuffer.allocate(3).asReadOnlyBuffer();
        boolean thrown = false;
        try { b.arrayOffset(); } catch (UnsupportedOperationException e) { thrown = true; }
        //@ check thrown;
    }

    public static void resetUnmarked() {
        DoubleBuffer b = DoubleBuffer.allocate(3);
        boolean thrown = false;
        try { b.reset(); } catch (InvalidMarkException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_markReset_1() {
        DoubleBuffer b = DoubleBuffer.allocate(6);
        b.position(2);
        DoubleBuffer r = b.mark();
        //@ check r != b;
    }

    public static void wrong_markReset_2() {
        DoubleBuffer b = DoubleBuffer.allocate(6);
        b.position(2);
        DoubleBuffer r = b.mark();
        b.position(5);
        r = b.reset();
        //@ check !(r == b & b.position() == 2 & b.limit() == 6);
    }

    public static void wrong_limitClear_1() {
        DoubleBuffer b = DoubleBuffer.allocate(6);
        b.position(3);
        DoubleBuffer r = b.limit(2);
        //@ check !(r == b & b.position() == 2 & b.limit() == 2);
    }

    public static void wrong_limitClear_2() {
        DoubleBuffer b = DoubleBuffer.allocate(6);
        b.position(3);
        DoubleBuffer r = b.limit(2);
        r = b.rewind();
        //@ check !(r == b & b.position() == 0 & b.limit() == 2);
    }

    public static void wrong_limitClear_3() {
        DoubleBuffer b = DoubleBuffer.allocate(6);
        b.position(3);
        DoubleBuffer r = b.limit(2);
        r = b.rewind();
        b.position(1);
        r = b.clear();
        //@ check !(r == b & b.position() == 0 & b.limit() == 6);
    }

    public static void wrong_limitAny_1(DoubleBuffer b, int n) {
        if (n < 0 || n > b.capacity()) return;
        int p = b.position();
        b.limit(n);
        //@ check b.limit() != n;
    }

    public static void wrong_limitAny_2(DoubleBuffer b, int n) {
        if (n < 0 || n > b.capacity()) return;
        int p = b.position();
        b.limit(n);
        //@ check !(b.position() == (p > n ? n : p));
    }

    public static void wrong_wholeArrays_1() {
        double[] a = new double[]{1, 2, 3, 4, 5};
        DoubleBuffer b = DoubleBuffer.wrap(a);
        b.position(1);
        DoubleBuffer r = b.put(new double[]{8, 9});
        //@ check !(r == b & a[0] == 1 & a[1] == 8 & a[2] == 9 & a[3] == 4 & b.position() == 3);
    }

    public static void wrong_wholeArrays_2() {
        double[] a = new double[]{1, 2, 3, 4, 5};
        DoubleBuffer b = DoubleBuffer.wrap(a);
        b.position(1);
        DoubleBuffer r = b.put(new double[]{8, 9});
        r = b.put(3, new double[]{6});
        //@ check !(r == b & b.position() == 3 & a[2] == 9 & a[3] == 6 & a[4] == 5);
    }

    public static void wrong_wholeArrays_3() {
        double[] a = new double[]{1, 2, 3, 4, 5};
        DoubleBuffer b = DoubleBuffer.wrap(a);
        b.position(1);
        DoubleBuffer r = b.put(new double[]{8, 9});
        r = b.put(3, new double[]{6});
        double[] d = new double[2];
        r = b.get(2, d);
        //@ check !(r == b & b.position() == 3 & d[0] == 9 & d[1] == 6);
    }

    public static void wrong_putGetAny(DoubleBuffer b, double x, int i) {
        if (b.isReadOnly() || i < 0 || i >= b.limit()) return;
        //@ assume x == x; // not a NaN
        b.put(i, new double[]{x});
        double[] d = new double[1];
        b.get(i, d);
        //@ check d[0] != x;
    }

    public static void wrong_arrayOffset_1() {
        DoubleBuffer b = DoubleBuffer.allocate(6);
        b.position(2);
        DoubleBuffer s = b.slice();
        int n = b.arrayOffset(), k = s.arrayOffset();
        //@ check n != 0;
    }

    public static void wrong_arrayOffset_2() {
        DoubleBuffer b = DoubleBuffer.allocate(6);
        b.position(2);
        DoubleBuffer s = b.slice();
        int n = b.arrayOffset(), k = s.arrayOffset();
        //@ check k != 2;
    }

    public static void wrong_badPut() {
        DoubleBuffer b = DoubleBuffer.allocate(3);
        boolean thrown = false;
        try { b.put(new double[4]); } catch (BufferOverflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badPutAt() {
        DoubleBuffer b = DoubleBuffer.allocate(3);
        boolean thrown = false;
        try { b.put(1, new double[3]); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badGetAt() {
        DoubleBuffer b = DoubleBuffer.allocate(3);
        boolean thrown = false;
        try { b.get(-1, new double[1]); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_noAccessibleArray() {
        DoubleBuffer b = DoubleBuffer.allocate(3).asReadOnlyBuffer();
        boolean thrown = false;
        try { b.arrayOffset(); } catch (UnsupportedOperationException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_resetUnmarked() {
        DoubleBuffer b = DoubleBuffer.allocate(3);
        boolean thrown = false;
        try { b.reset(); } catch (InvalidMarkException e) { thrown = true; }
        //@ check !thrown;
    }
}
