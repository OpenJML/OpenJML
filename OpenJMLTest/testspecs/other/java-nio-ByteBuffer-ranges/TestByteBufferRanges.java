import java.nio.*;

// The tests of exceptions are in java-nio-ByteBuffer-exceptions
// Part of the test of java.nio.ByteBuffer, split because of its running time
public class TestByteBufferRanges {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        allocateDirect();
        wrong_allocateDirect_1();
        wrong_allocateDirect_2();
        stateMethods();
        wrong_stateMethods_1();
        wrong_stateMethods_2();
        wrong_stateMethods_3();
        wrong_stateMethods_4();
        sliceRange();
        wrong_sliceRange_1();
        wrong_sliceRange_2();
        wrong_sliceRange_3();
        absoluteRanges();
        wrong_absoluteRanges_1();
        wrong_absoluteRanges_2();
        putBufferRange();
        wrong_putBufferRange_1();
        wrong_putBufferRange_2();
        charView();
        wrong_charView();
        shortView();
        wrong_shortView();
        floatView();
        wrong_floatView();
        longView();
        wrong_longView();
        doubleView();
        wrong_doubleView();
        mismatch(ByteBuffer.allocate(3), ByteBuffer.allocate(4));
        wrong_mismatch_1(ByteBuffer.allocate(3), ByteBuffer.allocate(4));
        wrong_mismatch_2(ByteBuffer.allocate(3), ByteBuffer.allocate(4));
        alignmentOffset(ByteBuffer.allocateDirect(8), 3);
        wrong_alignmentOffset_1(ByteBuffer.allocateDirect(8), 3);
        wrong_alignmentOffset_2(ByteBuffer.allocateDirect(8), 3);
        System.out.println("DONE");
    }

    public static void allocateDirect() throws Exception {
        ByteBuffer b = ByteBuffer.allocateDirect(8);
        //@ check b.isDirect() & b.position() == 0 & b.limit() == 8 & b.capacity() == 8 & !b.isReadOnly();
        b.put(1, (byte)5);
        byte x = b.get(1);
        //@ check x == 5;
    }

    public static void stateMethods() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.position(5);
        ByteBuffer r = b.limit(3);
        //@ check r == b & b.position() == 3 & b.limit() == 3;
        r = b.rewind();
        //@ check r == b & b.position() == 0 & b.limit() == 3;
        r = b.clear();
        //@ check r == b & b.position() == 0 & b.limit() == 8;
        b.position(4);
        r = b.flip();
        //@ check r == b & b.position() == 0 & b.limit() == 4;
    }

    public static void sliceRange() throws Exception {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        ByteBuffer s = b.slice(2, 3);
        //@ check s.position() == 0 & s.limit() == 3 & s.capacity() == 3;
        byte x = s.get(1);
        //@ check x == 4;
        boolean thrown = false;
        try { b.slice(4, 3); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void absoluteRanges() throws Exception {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        byte[] d = new byte[4];
        ByteBuffer r = b.get(2, d, 1, 2);
        //@ check r == b & b.position() == 0 & d[0] == 0 & d[1] == 3 & d[2] == 4 & d[3] == 0;
        r = b.put(0, new byte[]{7, 8, 9}, 1, 2);
        //@ check r == b & b.position() == 0 & a[0] == 8 & a[1] == 9 & a[2] == 3;
    }

    public static void putBufferRange() throws Exception {
        byte[] a = new byte[]{1, 2, 3, 4};
        ByteBuffer b = ByteBuffer.wrap(a);
        ByteBuffer s = ByteBuffer.wrap(new byte[]{7, 8, 9});
        ByteBuffer r = b.put(2, s, 1, 2);
        //@ check r == b & b.position() == 0 & s.position() == 0;
        //@ check a[1] == 2 & a[2] == 8 & a[3] == 9;
    }

    public static void charView() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(17);
        b.position(1);
        CharBuffer v = b.asCharBuffer();
        //@ check v.position() == 0 & v.limit() == 8 & v.capacity() == 8 & !v.hasArray() & !v.isReadOnly() & b.position() == 1;
    }

    public static void shortView() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(17);
        b.position(1);
        ShortBuffer v = b.asShortBuffer();
        //@ check v.position() == 0 & v.limit() == 8 & v.capacity() == 8 & b.position() == 1;
    }

    public static void floatView() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(17);
        b.position(1);
        FloatBuffer v = b.asFloatBuffer();
        //@ check v.position() == 0 & v.limit() == 4 & v.capacity() == 4 & b.position() == 1;
    }

    public static void longView() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(17);
        b.position(1);
        LongBuffer v = b.asLongBuffer();
        //@ check v.position() == 0 & v.limit() == 2 & v.capacity() == 2 & b.position() == 1;
    }

    public static void doubleView() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(17);
        b.position(1);
        DoubleBuffer v = b.asDoubleBuffer();
        //@ check v.position() == 0 & v.limit() == 2 & v.capacity() == 2 & b.position() == 1;
    }

    public static void mismatch(ByteBuffer a, ByteBuffer b) throws Exception {
        int k = a.mismatch(b), n = a.remaining(), m = b.remaining();
        //@ check -1 <= k;
        //@ check k <= n | k <= m;
    }

    public static void alignmentOffset(ByteBuffer b, int i) throws Exception {
        //@ assume i >= 0 & b.isDirect();
        int k = b.alignmentOffset(i, 4);
        //@ check 0 <= k & k < 4;
        boolean thrown = false;
        try { b.alignmentOffset(i, 3); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_allocateDirect_1() throws Exception {
        ByteBuffer b = ByteBuffer.allocateDirect(8);
        //@ check !(b.isDirect() & b.position() == 0 & b.limit() == 8 & b.capacity() == 8 & !b.isReadOnly());
    }

    public static void wrong_allocateDirect_2() throws Exception {
        ByteBuffer b = ByteBuffer.allocateDirect(8);
        b.put(1, (byte)5);
        byte x = b.get(1);
        //@ check x != 5;
    }

    public static void wrong_stateMethods_1() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.position(5);
        ByteBuffer r = b.limit(3);
        //@ check !(r == b & b.position() == 3 & b.limit() == 3);
    }

    public static void wrong_stateMethods_2() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.position(5);
        ByteBuffer r = b.limit(3);
        r = b.rewind();
        //@ check !(r == b & b.position() == 0 & b.limit() == 3);
    }

    public static void wrong_stateMethods_3() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.position(5);
        ByteBuffer r = b.limit(3);
        r = b.rewind();
        r = b.clear();
        //@ check !(r == b & b.position() == 0 & b.limit() == 8);
    }

    public static void wrong_stateMethods_4() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.position(5);
        ByteBuffer r = b.limit(3);
        r = b.rewind();
        r = b.clear();
        b.position(4);
        r = b.flip();
        //@ check !(r == b & b.position() == 0 & b.limit() == 4);
    }

    public static void wrong_sliceRange_1() throws Exception {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        ByteBuffer s = b.slice(2, 3);
        //@ check !(s.position() == 0 & s.limit() == 3 & s.capacity() == 3);
    }

    public static void wrong_sliceRange_2() throws Exception {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        ByteBuffer s = b.slice(2, 3);
        byte x = s.get(1);
        //@ check x != 4;
    }

    public static void wrong_sliceRange_3() throws Exception {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        ByteBuffer s = b.slice(2, 3);
        byte x = s.get(1);
        boolean thrown = false;
        try { b.slice(4, 3); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_absoluteRanges_1() throws Exception {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        byte[] d = new byte[4];
        ByteBuffer r = b.get(2, d, 1, 2);
        //@ check !(r == b & b.position() == 0 & d[0] == 0 & d[1] == 3 & d[2] == 4 & d[3] == 0);
    }

    public static void wrong_absoluteRanges_2() throws Exception {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        byte[] d = new byte[4];
        ByteBuffer r = b.get(2, d, 1, 2);
        r = b.put(0, new byte[]{7, 8, 9}, 1, 2);
        //@ check !(r == b & b.position() == 0 & a[0] == 8 & a[1] == 9 & a[2] == 3);
    }

    public static void wrong_putBufferRange_1() throws Exception {
        byte[] a = new byte[]{1, 2, 3, 4};
        ByteBuffer b = ByteBuffer.wrap(a);
        ByteBuffer s = ByteBuffer.wrap(new byte[]{7, 8, 9});
        ByteBuffer r = b.put(2, s, 1, 2);
        //@ check !(r == b & b.position() == 0 & s.position() == 0);
    }

    public static void wrong_putBufferRange_2() throws Exception {
        byte[] a = new byte[]{1, 2, 3, 4};
        ByteBuffer b = ByteBuffer.wrap(a);
        ByteBuffer s = ByteBuffer.wrap(new byte[]{7, 8, 9});
        ByteBuffer r = b.put(2, s, 1, 2);
        //@ check !(a[1] == 2 & a[2] == 8 & a[3] == 9);
    }

    public static void wrong_charView() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(17);
        b.position(1);
        CharBuffer v = b.asCharBuffer();
        //@ check !(v.position() == 0 & v.limit() == 8 & v.capacity() == 8 & !v.hasArray() & !v.isReadOnly() & b.position() == 1);
    }

    public static void wrong_shortView() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(17);
        b.position(1);
        ShortBuffer v = b.asShortBuffer();
        //@ check !(v.position() == 0 & v.limit() == 8 & v.capacity() == 8 & b.position() == 1);
    }

    public static void wrong_floatView() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(17);
        b.position(1);
        FloatBuffer v = b.asFloatBuffer();
        //@ check !(v.position() == 0 & v.limit() == 4 & v.capacity() == 4 & b.position() == 1);
    }

    public static void wrong_longView() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(17);
        b.position(1);
        LongBuffer v = b.asLongBuffer();
        //@ check !(v.position() == 0 & v.limit() == 2 & v.capacity() == 2 & b.position() == 1);
    }

    public static void wrong_doubleView() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(17);
        b.position(1);
        DoubleBuffer v = b.asDoubleBuffer();
        //@ check !(v.position() == 0 & v.limit() == 2 & v.capacity() == 2 & b.position() == 1);
    }

    public static void wrong_mismatch_1(ByteBuffer a, ByteBuffer b) throws Exception {
        int k = a.mismatch(b), n = a.remaining(), m = b.remaining();
        //@ check !(-1 <= k);
    }

    public static void wrong_mismatch_2(ByteBuffer a, ByteBuffer b) throws Exception {
        int k = a.mismatch(b), n = a.remaining(), m = b.remaining();
        //@ check !(k <= n | k <= m);
    }

    public static void wrong_alignmentOffset_1(ByteBuffer b, int i) throws Exception {
        //@ assume i >= 0 & b.isDirect();
        int k = b.alignmentOffset(i, 4);
        //@ check !(0 <= k & k < 4);
    }

    public static void wrong_alignmentOffset_2(ByteBuffer b, int i) throws Exception {
        //@ assume i >= 0 & b.isDirect();
        int k = b.alignmentOffset(i, 4);
        boolean thrown = false;
        try { b.alignmentOffset(i, 3); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }
}
