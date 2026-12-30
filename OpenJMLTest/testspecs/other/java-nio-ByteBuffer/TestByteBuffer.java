import java.nio.*;

// The tests of exceptions are in java-nio-ByteBuffer-exceptions
public class TestByteBuffer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        allocate();
        wrapAll();
        wrapRange();
        sliceOfSlice();
        duplicate();
        readOnly();
        getByte();
        putByte();
        getArray();
        getArrayRange();
        getOwnArray();
        putArray();
        putArrayRange();
        putOwnArray();
        putBuffer();
        shortValues();
        intValues();
        longValues();
        byteOrder();
        otherValues();
        absoluteArrays();
        compact();
        view();
        alignedSlice();
        wrong_alignedSlice();
        wrong_byteOrder();
        wrong_sliceOffset();
        wrong_sliceGetArray();
        wrong_putShortMoves();
        wrong_getOwnArray();
        wrong_duplicateShares();
        badCapacity(-1);
        putItself(ByteBuffer.allocate(2));
        compactReadOnly(ByteBuffer.allocate(2));
        getCharAtEnd();
        putCharAtEnd();
        putCharReadOnly();
        badCharIndex(1);
        getShortAtEnd();
        putShortAtEnd();
        putShortReadOnly();
        badShortIndex(1);
        getIntAtEnd();
        putIntAtEnd();
        putIntReadOnly();
        badIntIndex(1);
        getLongAtEnd();
        putLongAtEnd();
        putLongReadOnly();
        badLongIndex(1);
        getFloatAtEnd();
        putFloatAtEnd();
        putFloatReadOnly();
        badFloatIndex(1);
        getDoubleAtEnd();
        putDoubleAtEnd();
        putDoubleReadOnly();
        badDoubleIndex(1);
        badPutIndex(1);
        badUnit(3);
        overrides(ByteBuffer.allocate(2));
        System.out.println("DONE");
    }

    public static void allocate() {
        ByteBuffer b = ByteBuffer.allocate(8);
        //@ check b.position() == 0 && b.limit() == 8 && b.capacity() == 8;
        //@ check b.hasArray() && !b.isReadOnly();
        boolean d = b.isDirect();
        //@ check !d;
    }

    public static void wrapAll() {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        byte[] h = b.array();
        //@ check h == a;
        //@ check b.position() == 0 && b.limit() == 6 && b.arrayOffset() == 0;
    }

    public static void wrapRange() {
        byte[] a = new byte[6];
        ByteBuffer b = ByteBuffer.wrap(a, 2, 3);
        //@ check b.position() == 2 && b.limit() == 5 && b.capacity() == 6 && b.arrayOffset() == 0;
    }

    public static void sliceOfSlice() {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        b.position(2);
        ByteBuffer s = b.slice();
        s.position(1);
        ByteBuffer t = s.slice();
        //@ check t.arrayOffset() == 3 && t.capacity() == 3 && t.position() == 0;
        byte x = t.get();
        //@ check x == 4;
    }

    public static void duplicate() {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        b.position(2);
        b.mark();
        ByteBuffer d = b.duplicate();
        d.position(4);
        d.reset();
        //@ check d.position() == 2 && b.position() == 2;
        d.put((byte)9);
        //@ check a[2] == 9;
    }

    public static void readOnly() {
        ByteBuffer b = ByteBuffer.allocate(8).asReadOnlyBuffer();
        //@ check b.isReadOnly() && !b.hasArray();
        boolean threw = false;
        try { b.put((byte)1); } catch (ReadOnlyBufferException e) { threw = true; }
        //@ check threw;
    }

    public static void getByte() {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        byte x = b.get();
        byte y = b.get(4);
        //@ check x == 1 && y == 5 && b.position() == 1;
    }

    public static void putByte() {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.put((byte)7);
        b.put(3, (byte)8);
        byte x = b.get(0);
        byte y = b.get(3);
        //@ check x == 7 && y == 8 && b.position() == 1;
    }

    public static void getArray() {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        b.position(2);
        ByteBuffer s = b.slice();
        byte[] d = new byte[2];
        s.get(d);
        //@ check d[0] == 3 && d[1] == 4 && s.position() == 2;
    }

    public static void getArrayRange() {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        byte[] d = new byte[4];
        b.position(1);
        b.get(d, 1, 2);
        //@ check d[0] == 0 && d[1] == 2 && d[2] == 3 && d[3] == 0 && b.position() == 3;
    }

    public static void getOwnArray() {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        b.position(1);
        b.get(a, 0, 3);
        //@ check a[0] == 2 && a[1] == 3 && a[2] == 4 && a[3] == 4;
    }

    public static void putArray() {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        b.position(2);
        b.put(new byte[]{8, 9});
        //@ check a[1] == 2 && a[2] == 8 && a[3] == 9 && a[4] == 5 && b.position() == 4;
    }

    public static void putArrayRange() {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        b.position(2);
        b.put(new byte[]{7, 8, 9}, 1, 2);
        //@ check a[1] == 2 && a[2] == 8 && a[3] == 9 && a[4] == 5 && b.position() == 4;
    }

    public static void putOwnArray() {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        b.position(1);
        b.put(a, 0, 3);
        //@ check a[0] == 1 && a[1] == 1 && a[2] == 2 && a[3] == 3 && a[4] == 5;
    }

    public static void putBuffer() {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        b.position(1);
        ByteBuffer s = ByteBuffer.wrap(new byte[]{8, 9});
        b.put(s);
        //@ check a[0] == 1 && a[1] == 8 && a[2] == 9 && a[3] == 4;
        //@ check b.position() == 3 && s.position() == 2;
    }

    public static void shortValues() {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.putShort(2, (short)300);
        short x = b.getShort(2);
        //@ check x == 300 && b.position() == 0;
        b.putShort((short)-2);
        short y = b.getShort(0);
        //@ check y == -2 && b.position() == 2;
        short z = b.getShort();
        //@ check z == 300 && b.position() == 4;
    }

    public static void intValues() {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.putInt(4, 70000);
        int x = b.getInt(4);
        //@ check x == 70000 && b.position() == 0;
        b.putInt(-2);
        int y = b.getInt(0);
        //@ check y == -2 && b.position() == 4;
    }

    public static void longValues() {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.putLong(0, 5L);
        long x = b.getLong(0);
        //@ check x == 5L && b.position() == 0;
        b.putLong(-2L);
        long y = b.getLong(0);
        //@ check y == -2L && b.position() == 8;
    }

    public static void wrong_sliceOffset() {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        b.position(2);
        ByteBuffer s = b.slice();
        s.position(1);
        int k = s.slice().arrayOffset();
        //@ check k == 1;
    }

    public static void wrong_sliceGetArray() {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        b.position(2);
        ByteBuffer s = b.slice();
        s.get(new byte[2]);
        //@ check false;
    }

    public static void wrong_putShortMoves() {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.putShort(0, (short)1);
        //@ check b.position() == 2;
    }

    public static void wrong_getOwnArray() {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        b.position(1);
        b.get(a, 0, 3);
        //@ check a[1] == 2;
    }

    public static void wrong_duplicateShares() {
        byte[] a = new byte[]{1, 2, 3, 4, 5, 6};
        ByteBuffer b = ByteBuffer.wrap(a);
        ByteBuffer d = b.duplicate();
        d.put((byte)9);
        //@ check a[0] == 1;
    }

    public static void byteOrder() {
        ByteBuffer b = ByteBuffer.wrap(new byte[]{ 1, 2, 3, 4 });
        ByteOrder o = b.order();
        //@ check o == ByteOrder.BIG_ENDIAN;
        short s = b.getShort(0);
        //@ check s == 258;
        b.order(ByteOrder.LITTLE_ENDIAN);
        o = b.order();
        //@ check o == ByteOrder.LITTLE_ENDIAN;
    }

    // With the bytes in little-endian order the value is 513
    public static void wrong_byteOrder() {
        ByteBuffer b = ByteBuffer.wrap(new byte[]{ 1, 2, 3, 4 });
        b.order(ByteOrder.LITTLE_ENDIAN);
        short s = b.getShort(0);
        //@ check s == 258;
    }

    public static void otherValues() {
        ByteBuffer b = ByteBuffer.allocate(16);
        b.putChar('a');
        char c = b.getChar(0);
        //@ check c == 'a' & b.position() == 2;
        b.putDouble(8, 2.5);
        double d = b.getDouble(8);
        //@ check d == 2.5 & b.position() == 2;
    }

    public static void absoluteArrays() {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.put(2, new byte[]{ 1, 2, 3 });
        byte[] a = new byte[2];
        b.get(3, a);
        //@ check a[0] == 2 & a[1] == 3 & b.position() == 0;
    }

    public static void compact() {
        byte[] a = new byte[]{ 1, 2, 3, 4 };
        ByteBuffer b = ByteBuffer.wrap(a);
        b.position(3).compact();
        //@ check a[0] == 4 & b.position() == 1 & b.limit() == 4;
    }

    public static void view() {
        ByteBuffer b = ByteBuffer.allocate(10);
        IntBuffer i = b.asIntBuffer();
        //@ check i.capacity() == 2 & i.position() == 0 & !i.hasArray();
    }

    public static void alignedSlice() {
        ByteBuffer b = ByteBuffer.allocate(20);
        b.position(3);
        ByteBuffer s = b.alignedSlice(4);
        //@ check s.position() == 0 & s.capacity() <= 17 & !s.isReadOnly();
    }

    public static void wrong_alignedSlice() {
        ByteBuffer b = ByteBuffer.allocate(20);
        ByteBuffer s = b.alignedSlice(4);
        //@ check s.isReadOnly(); // ERROR
    }

    public static void badCapacity(int n) throws Exception {
        if (n >= 0) return;
        boolean t0 = false;
        try { ByteBuffer b = ByteBuffer.allocate(n); } catch (IllegalArgumentException e) { t0 = true; }
        boolean t1 = false;
        try { ByteBuffer c = ByteBuffer.allocateDirect(n); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t0 & t1;
    }

    public static void putItself(ByteBuffer b) throws Exception {
        if (b.isReadOnly()) return;
        boolean t = false;
        try { b.put(b); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void compactReadOnly(ByteBuffer b) throws Exception {
        ByteBuffer c = b.asReadOnlyBuffer();
        boolean t = false;
        try { c.compact(); } catch (ReadOnlyBufferException e) { t = true; }
        //@ check t;
    }

    public static void getCharAtEnd() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean t = false;
        try { char v = b.getChar(); } catch (BufferUnderflowException e) { t = true; }
        //@ check t;
    }

    public static void putCharAtEnd() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean t = false;
        try { b.putChar('a'); } catch (BufferOverflowException e) { t = true; }
        //@ check t;
    }

    public static void putCharReadOnly() throws Exception {
        ByteBuffer c = ByteBuffer.allocate(8).asReadOnlyBuffer();
        boolean t0 = false;
        try { c.putChar('a'); } catch (ReadOnlyBufferException e) { t0 = true; }
        boolean t1 = false;
        try { c.putChar(0, 'a'); } catch (ReadOnlyBufferException e) { t1 = true; }
        //@ check t0 & t1;
    }

    public static void badCharIndex(int i) throws Exception {
        if (i == 0) return;
        ByteBuffer b = ByteBuffer.allocate(2);
        boolean t = false;
        try { char v = b.getChar(i); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void getShortAtEnd() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean t = false;
        try { short v = b.getShort(); } catch (BufferUnderflowException e) { t = true; }
        //@ check t;
    }

    public static void putShortAtEnd() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean t = false;
        try { b.putShort((short)1); } catch (BufferOverflowException e) { t = true; }
        //@ check t;
    }

    public static void putShortReadOnly() throws Exception {
        ByteBuffer c = ByteBuffer.allocate(8).asReadOnlyBuffer();
        boolean t0 = false;
        try { c.putShort((short)1); } catch (ReadOnlyBufferException e) { t0 = true; }
        boolean t1 = false;
        try { c.putShort(0, (short)1); } catch (ReadOnlyBufferException e) { t1 = true; }
        //@ check t0 & t1;
    }

    public static void badShortIndex(int i) throws Exception {
        if (i == 0) return;
        ByteBuffer b = ByteBuffer.allocate(2);
        boolean t = false;
        try { short v = b.getShort(i); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void getIntAtEnd() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean t = false;
        try { int v = b.getInt(); } catch (BufferUnderflowException e) { t = true; }
        //@ check t;
    }

    public static void putIntAtEnd() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean t = false;
        try { b.putInt(1); } catch (BufferOverflowException e) { t = true; }
        //@ check t;
    }

    public static void putIntReadOnly() throws Exception {
        ByteBuffer c = ByteBuffer.allocate(8).asReadOnlyBuffer();
        boolean t0 = false;
        try { c.putInt(1); } catch (ReadOnlyBufferException e) { t0 = true; }
        boolean t1 = false;
        try { c.putInt(0, 1); } catch (ReadOnlyBufferException e) { t1 = true; }
        //@ check t0 & t1;
    }

    public static void badIntIndex(int i) throws Exception {
        if (i == 0) return;
        ByteBuffer b = ByteBuffer.allocate(4);
        boolean t = false;
        try { int v = b.getInt(i); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void getLongAtEnd() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean t = false;
        try { long v = b.getLong(); } catch (BufferUnderflowException e) { t = true; }
        //@ check t;
    }

    public static void putLongAtEnd() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean t = false;
        try { b.putLong(1L); } catch (BufferOverflowException e) { t = true; }
        //@ check t;
    }

    public static void putLongReadOnly() throws Exception {
        ByteBuffer c = ByteBuffer.allocate(8).asReadOnlyBuffer();
        boolean t0 = false;
        try { c.putLong(1L); } catch (ReadOnlyBufferException e) { t0 = true; }
        boolean t1 = false;
        try { c.putLong(0, 1L); } catch (ReadOnlyBufferException e) { t1 = true; }
        //@ check t0 & t1;
    }

    public static void badLongIndex(int i) throws Exception {
        if (i == 0) return;
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean t = false;
        try { long v = b.getLong(i); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void getFloatAtEnd() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean t = false;
        try { float v = b.getFloat(); } catch (BufferUnderflowException e) { t = true; }
        //@ check t;
    }

    public static void putFloatAtEnd() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean t = false;
        try { b.putFloat(1.0f); } catch (BufferOverflowException e) { t = true; }
        //@ check t;
    }

    public static void putFloatReadOnly() throws Exception {
        ByteBuffer c = ByteBuffer.allocate(8).asReadOnlyBuffer();
        boolean t0 = false;
        try { c.putFloat(1.0f); } catch (ReadOnlyBufferException e) { t0 = true; }
        boolean t1 = false;
        try { c.putFloat(0, 1.0f); } catch (ReadOnlyBufferException e) { t1 = true; }
        //@ check t0 & t1;
    }

    public static void badFloatIndex(int i) throws Exception {
        if (i == 0) return;
        ByteBuffer b = ByteBuffer.allocate(4);
        boolean t = false;
        try { float v = b.getFloat(i); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void getDoubleAtEnd() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean t = false;
        try { double v = b.getDouble(); } catch (BufferUnderflowException e) { t = true; }
        //@ check t;
    }

    public static void putDoubleAtEnd() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean t = false;
        try { b.putDouble(1.0); } catch (BufferOverflowException e) { t = true; }
        //@ check t;
    }

    public static void putDoubleReadOnly() throws Exception {
        ByteBuffer c = ByteBuffer.allocate(8).asReadOnlyBuffer();
        boolean t0 = false;
        try { c.putDouble(1.0); } catch (ReadOnlyBufferException e) { t0 = true; }
        boolean t1 = false;
        try { c.putDouble(0, 1.0); } catch (ReadOnlyBufferException e) { t1 = true; }
        //@ check t0 & t1;
    }

    public static void badDoubleIndex(int i) throws Exception {
        if (i == 0) return;
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean t = false;
        try { double v = b.getDouble(i); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void badPutIndex(int i) throws Exception {
        if (i == 0) return;
        ByteBuffer b = ByteBuffer.allocate(4), c = ByteBuffer.allocate(8);
        boolean t = false, u = false;
        try { b.putFloat(i, 1.0f); } catch (IndexOutOfBoundsException e) { t = true; }
        try { c.putDouble(i, 1.0); } catch (IndexOutOfBoundsException e) { u = true; }
        //@ check t & u;
    }

    public static void badUnit(int n) throws Exception {
        if (n != 3 && n != 0 && n != -2) return;
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean t = false;
        try { ByteBuffer c = b.alignedSlice(n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void overrides(ByteBuffer b) throws Exception {
        String s = b.toString();
        int c = b.compareTo(b);
        boolean e = b.equals(b);
        int h = b.hashCode();
        int k = b.hashCode();
        //@ check s != null & c == 0 & e & h == k;
    }
}
