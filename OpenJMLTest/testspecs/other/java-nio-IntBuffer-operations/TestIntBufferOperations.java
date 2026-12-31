import java.nio.*;

// Part of the test of java.nio.IntBuffer, split because of its running time
public class TestIntBufferOperations {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        limitAny(IntBuffer.allocate(6), 4);
        wrong_limitAny_1(IntBuffer.allocate(6), 4);
        wrong_limitAny_2(IntBuffer.allocate(6), 4);
        putGetAny(IntBuffer.allocate(6), 7, 3);
        wrong_putGetAny(IntBuffer.allocate(6), 7, 3);
        markReset();
        wrong_markReset_1();
        wrong_markReset_2();
        limitClear();
        wrong_limitClear_1();
        wrong_limitClear_2();
        wrong_limitClear_3();
        wholeArrays();
        wrong_wholeArrays_1();
        wrong_wholeArrays_2();
        wrong_wholeArrays_3();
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
        IntBuffer b = IntBuffer.allocate(6);
        b.position(2);
        IntBuffer r = b.mark();
        //@ check r == b;
        b.position(5);
        r = b.reset();
        //@ check r == b & b.position() == 2 & b.limit() == 6;
    }

    public static void limitClear() {
        IntBuffer b = IntBuffer.allocate(6);
        b.position(3);
        IntBuffer r = b.limit(2);
        //@ check r == b & b.position() == 2 & b.limit() == 2;
        r = b.rewind();
        //@ check r == b & b.position() == 0 & b.limit() == 2;
        b.position(1);
        r = b.clear();
        //@ check r == b & b.position() == 0 & b.limit() == 6;
    }

    public static void limitAny(IntBuffer b, int n) {
        if (n < 0 || n > b.capacity()) return;
        int p = b.position();
        b.limit(n);
        //@ check b.limit() == n;
        //@ check b.position() == (p > n ? n : p);
    }

    public static void wholeArrays() {
        int[] a = new int[]{1, 2, 3, 4, 5};
        IntBuffer b = IntBuffer.wrap(a);
        b.position(1);
        IntBuffer r = b.put(new int[]{8, 9});
        //@ check r == b & a[0] == 1 & a[1] == 8 & a[2] == 9 & a[3] == 4 & b.position() == 3;
        r = b.put(3, new int[]{6});
        //@ check r == b & b.position() == 3 & a[2] == 9 & a[3] == 6 & a[4] == 5;
        int[] d = new int[2];
        r = b.get(2, d);
        //@ check r == b & b.position() == 3 & d[0] == 9 & d[1] == 6;
    }

    public static void putGetAny(IntBuffer b, int x, int i) {
        if (b.isReadOnly() || i < 0 || i >= b.limit()) return;
        b.put(i, new int[]{x});
        int[] d = new int[1];
        b.get(i, d);
        //@ check d[0] == x;
    }

    public static void arrayOffset() {
        IntBuffer b = IntBuffer.allocate(6);
        b.position(2);
        IntBuffer s = b.slice();
        int n = b.arrayOffset(), k = s.arrayOffset();
        //@ check n == 0;
        //@ check k == 2;
    }

    public static void badPut() {
        IntBuffer b = IntBuffer.allocate(3);
        boolean thrown = false;
        try { b.put(new int[4]); } catch (BufferOverflowException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badPutAt() {
        IntBuffer b = IntBuffer.allocate(3);
        boolean thrown = false;
        try { b.put(1, new int[3]); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badGetAt() {
        IntBuffer b = IntBuffer.allocate(3);
        boolean thrown = false;
        try { b.get(-1, new int[1]); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void noAccessibleArray() {
        IntBuffer b = IntBuffer.allocate(3).asReadOnlyBuffer();
        boolean thrown = false;
        try { b.arrayOffset(); } catch (UnsupportedOperationException e) { thrown = true; }
        //@ check thrown;
    }

    public static void resetUnmarked() {
        IntBuffer b = IntBuffer.allocate(3);
        boolean thrown = false;
        try { b.reset(); } catch (InvalidMarkException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_markReset_1() {
        IntBuffer b = IntBuffer.allocate(6);
        b.position(2);
        IntBuffer r = b.mark();
        //@ check r != b;
    }

    public static void wrong_markReset_2() {
        IntBuffer b = IntBuffer.allocate(6);
        b.position(2);
        IntBuffer r = b.mark();
        b.position(5);
        r = b.reset();
        //@ check !(r == b & b.position() == 2 & b.limit() == 6);
    }

    public static void wrong_limitClear_1() {
        IntBuffer b = IntBuffer.allocate(6);
        b.position(3);
        IntBuffer r = b.limit(2);
        //@ check !(r == b & b.position() == 2 & b.limit() == 2);
    }

    public static void wrong_limitClear_2() {
        IntBuffer b = IntBuffer.allocate(6);
        b.position(3);
        IntBuffer r = b.limit(2);
        r = b.rewind();
        //@ check !(r == b & b.position() == 0 & b.limit() == 2);
    }

    public static void wrong_limitClear_3() {
        IntBuffer b = IntBuffer.allocate(6);
        b.position(3);
        IntBuffer r = b.limit(2);
        r = b.rewind();
        b.position(1);
        r = b.clear();
        //@ check !(r == b & b.position() == 0 & b.limit() == 6);
    }

    public static void wrong_limitAny_1(IntBuffer b, int n) {
        if (n < 0 || n > b.capacity()) return;
        int p = b.position();
        b.limit(n);
        //@ check b.limit() != n;
    }

    public static void wrong_limitAny_2(IntBuffer b, int n) {
        if (n < 0 || n > b.capacity()) return;
        int p = b.position();
        b.limit(n);
        //@ check !(b.position() == (p > n ? n : p));
    }

    public static void wrong_wholeArrays_1() {
        int[] a = new int[]{1, 2, 3, 4, 5};
        IntBuffer b = IntBuffer.wrap(a);
        b.position(1);
        IntBuffer r = b.put(new int[]{8, 9});
        //@ check !(r == b & a[0] == 1 & a[1] == 8 & a[2] == 9 & a[3] == 4 & b.position() == 3);
    }

    public static void wrong_wholeArrays_2() {
        int[] a = new int[]{1, 2, 3, 4, 5};
        IntBuffer b = IntBuffer.wrap(a);
        b.position(1);
        IntBuffer r = b.put(new int[]{8, 9});
        r = b.put(3, new int[]{6});
        //@ check !(r == b & b.position() == 3 & a[2] == 9 & a[3] == 6 & a[4] == 5);
    }

    public static void wrong_wholeArrays_3() {
        int[] a = new int[]{1, 2, 3, 4, 5};
        IntBuffer b = IntBuffer.wrap(a);
        b.position(1);
        IntBuffer r = b.put(new int[]{8, 9});
        r = b.put(3, new int[]{6});
        int[] d = new int[2];
        r = b.get(2, d);
        //@ check !(r == b & b.position() == 3 & d[0] == 9 & d[1] == 6);
    }

    public static void wrong_putGetAny(IntBuffer b, int x, int i) {
        if (b.isReadOnly() || i < 0 || i >= b.limit()) return;
        b.put(i, new int[]{x});
        int[] d = new int[1];
        b.get(i, d);
        //@ check d[0] != x;
    }

    public static void wrong_arrayOffset_1() {
        IntBuffer b = IntBuffer.allocate(6);
        b.position(2);
        IntBuffer s = b.slice();
        int n = b.arrayOffset(), k = s.arrayOffset();
        //@ check n != 0;
    }

    public static void wrong_arrayOffset_2() {
        IntBuffer b = IntBuffer.allocate(6);
        b.position(2);
        IntBuffer s = b.slice();
        int n = b.arrayOffset(), k = s.arrayOffset();
        //@ check k != 2;
    }

    public static void wrong_badPut() {
        IntBuffer b = IntBuffer.allocate(3);
        boolean thrown = false;
        try { b.put(new int[4]); } catch (BufferOverflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badPutAt() {
        IntBuffer b = IntBuffer.allocate(3);
        boolean thrown = false;
        try { b.put(1, new int[3]); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badGetAt() {
        IntBuffer b = IntBuffer.allocate(3);
        boolean thrown = false;
        try { b.get(-1, new int[1]); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_noAccessibleArray() {
        IntBuffer b = IntBuffer.allocate(3).asReadOnlyBuffer();
        boolean thrown = false;
        try { b.arrayOffset(); } catch (UnsupportedOperationException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_resetUnmarked() {
        IntBuffer b = IntBuffer.allocate(3);
        boolean thrown = false;
        try { b.reset(); } catch (InvalidMarkException e) { thrown = true; }
        //@ check !thrown;
    }
}
