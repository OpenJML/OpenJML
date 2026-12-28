import java.nio.*;

// The exceptions thrown by ByteBuffer methods; the rest of the tests are in java-nio-ByteBuffer.
// In two folders because of the time limit for a test
public class TestByteBufferExceptions {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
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
        wrong_getEmpty();
        wrong_getShortIndex();
        wrong_putIntIndex();
        wrong_putRangeTooLong();
        wrong_putRangeInvalid();
        System.out.println("DONE");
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
}
