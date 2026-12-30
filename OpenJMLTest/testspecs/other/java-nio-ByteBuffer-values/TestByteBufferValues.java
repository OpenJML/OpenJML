import java.nio.*;

// The tests of exceptions are in java-nio-ByteBuffer-exceptions
// Part of the test of java.nio.ByteBuffer, split because of its running time
public class TestByteBufferValues {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        relativeChar();
        wrong_relativeChar();
        relativeInt();
        wrong_relativeInt();
        relativeLong();
        wrong_relativeLong();
        floatValues(1.5f);
        wrong_floatValues_1(1.5f);
        wrong_floatValues_2(1.5f);
        wrong_floatValues_3(1.5f);
        doubleValues(2.5);
        wrong_doubleValues_1(2.5);
        wrong_doubleValues_2(2.5);
        floatUnderflow();
        wrong_floatUnderflow();
        doubleOverflow();
        wrong_doubleOverflow();
        badCharIndex();
        wrong_badCharIndex();
        System.out.println("DONE");
    }

    public static void relativeChar() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(4);
        b.putChar(2, 'x');
        b.position(2);
        char c = b.getChar();
        //@ check c == 'x' & b.position() == 4;
    }

    public static void relativeInt() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.position(4);
        b.putInt(4, 1234);
        int i = b.getInt();
        //@ check i == 1234 & b.position() == 8;
    }

    public static void relativeLong() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.putLong(0, 98765L);
        long l = b.getLong();
        //@ check l == 98765L & b.position() == 8;
    }

    public static void floatValues(float f) throws Exception {
        //@ assume f == f; // not a NaN
        ByteBuffer b = ByteBuffer.allocate(8);
        ByteBuffer r = b.putFloat(f);
        //@ check r == b & b.position() == 4;
        b.rewind();
        float g = b.getFloat();
        //@ check g == f;
        b.putFloat(4, f);
        g = b.getFloat(4);
        //@ check g == f & b.position() == 4;
    }

    public static void doubleValues(double d) throws Exception {
        //@ assume d == d; // not a NaN
        ByteBuffer b = ByteBuffer.allocate(8);
        ByteBuffer r = b.putDouble(d);
        //@ check r == b & b.position() == 8;
        b.rewind();
        double e = b.getDouble();
        //@ check e == d & b.position() == 8;
    }

    public static void floatUnderflow() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean thrown = false;
        try { b.getFloat(); } catch (BufferUnderflowException e) { thrown = true; }
        //@ check thrown;
    }

    public static void doubleOverflow() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean thrown = false;
        try { b.putDouble(1.0); } catch (BufferOverflowException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badCharIndex() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean thrown = false;
        try { b.putChar(0, 'a'); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_relativeChar() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(4);
        b.putChar(2, 'x');
        b.position(2);
        char c = b.getChar();
        //@ check !(c == 'x' & b.position() == 4);
    }

    public static void wrong_relativeInt() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.position(4);
        b.putInt(4, 1234);
        int i = b.getInt();
        //@ check !(i == 1234 & b.position() == 8);
    }

    public static void wrong_relativeLong() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(8);
        b.putLong(0, 98765L);
        long l = b.getLong();
        //@ check !(l == 98765L & b.position() == 8);
    }

    public static void wrong_floatValues_1(float f) throws Exception {
        //@ assume f == f; // not a NaN
        ByteBuffer b = ByteBuffer.allocate(8);
        ByteBuffer r = b.putFloat(f);
        //@ check !(r == b & b.position() == 4);
    }

    public static void wrong_floatValues_2(float f) throws Exception {
        //@ assume f == f; // not a NaN
        ByteBuffer b = ByteBuffer.allocate(8);
        ByteBuffer r = b.putFloat(f);
        b.rewind();
        float g = b.getFloat();
        //@ check g != f;
    }

    public static void wrong_floatValues_3(float f) throws Exception {
        //@ assume f == f; // not a NaN
        ByteBuffer b = ByteBuffer.allocate(8);
        ByteBuffer r = b.putFloat(f);
        b.rewind();
        float g = b.getFloat();
        b.putFloat(4, f);
        g = b.getFloat(4);
        //@ check !(g == f & b.position() == 4);
    }

    public static void wrong_doubleValues_1(double d) throws Exception {
        //@ assume d == d; // not a NaN
        ByteBuffer b = ByteBuffer.allocate(8);
        ByteBuffer r = b.putDouble(d);
        //@ check !(r == b & b.position() == 8);
    }

    public static void wrong_doubleValues_2(double d) throws Exception {
        //@ assume d == d; // not a NaN
        ByteBuffer b = ByteBuffer.allocate(8);
        ByteBuffer r = b.putDouble(d);
        b.rewind();
        double e = b.getDouble();
        //@ check !(e == d & b.position() == 8);
    }

    public static void wrong_floatUnderflow() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean thrown = false;
        try { b.getFloat(); } catch (BufferUnderflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_doubleOverflow() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean thrown = false;
        try { b.putDouble(1.0); } catch (BufferOverflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badCharIndex() throws Exception {
        ByteBuffer b = ByteBuffer.allocate(1);
        boolean thrown = false;
        try { b.putChar(0, 'a'); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }
}
