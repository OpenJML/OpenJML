import java.nio.*;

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
        getEmpty();
        getIndexTooLarge();
        getShortIndexTooLarge();
        getIntIndexTooLarge();
        getLongIndexNegative();
        putShortIndexNegative();
        putIntIndexNegative();
        putLongIndexTooLarge();
        getArrayTooLong();
        putArrayTooLong();
        putRangeTooLong();
        putRangeInvalid();
        putBufferTooLong();
        wrong_sliceOffset();
        wrong_sliceGetArray();
        wrong_getEmpty();
        wrong_getShortIndex();
        wrong_putIntIndex();
        wrong_putShortMoves();
        wrong_putRangeTooLong();
        wrong_putRangeInvalid();
        wrong_getOwnArray();
        wrong_duplicateShares();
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

    public static void getEmpty() {
        ByteBuffer b = ByteBuffer.allocate(0);
        boolean threw = false;
        try { b.get(); } catch (BufferUnderflowException e) { threw = true; }
        //@ check threw;
    }

    public static void getIndexTooLarge() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.get(8); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void getShortIndexTooLarge() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.getShort(7); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void getIntIndexTooLarge() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.getInt(5); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void getLongIndexNegative() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.getLong(-1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void putShortIndexNegative() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.putShort(-1, (short)1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void putIntIndexNegative() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.putInt(-1, 1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void putLongIndexTooLarge() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.putLong(1, 1L); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void getArrayTooLong() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.get(new byte[9]); } catch (BufferUnderflowException e) { threw = true; }
        //@ check threw;
    }

    public static void putArrayTooLong() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.put(new byte[9]); } catch (BufferOverflowException e) { threw = true; }
        //@ check threw;
    }

    public static void putRangeTooLong() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.put(new byte[9], 0, 9); } catch (BufferOverflowException e) { threw = true; }
        //@ check threw;
    }

    public static void putRangeInvalid() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.put(new byte[2], 0, 4); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void putBufferTooLong() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.put(ByteBuffer.allocate(9)); } catch (BufferOverflowException e) { threw = true; }
        //@ check threw;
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

    public static void wrong_getEmpty() {
        ByteBuffer b = ByteBuffer.allocate(0);
        boolean threw = false;
        try { b.get(); } catch (BufferUnderflowException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_getShortIndex() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.getShort(7); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_putIntIndex() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.putInt(-1, 1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_putShortMoves() {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.putShort(0, (short)1);
        //@ check b.position() == 2;
    }

    public static void wrong_putRangeTooLong() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.put(new byte[9], 0, 9); } catch (BufferOverflowException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_putRangeInvalid() {
        ByteBuffer b = ByteBuffer.allocate(8);
        boolean threw = false;
        try { b.put(new byte[2], 0, 4); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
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
}
