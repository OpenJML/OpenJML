import java.nio.*;

public class TestBuffer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        initial();
        markAndReset();
        markKept();
        limitLowersPosition();
        limitKeepsPosition();
        clear();
        flip();
        rewind();
        resetUnmarked();
        resetAfterPosition();
        resetAfterLimit();
        resetAfterClear();
        resetAfterFlip();
        resetAfterRewind();
        wrong_positionBelowMark();
        wrong_limitKeepsPosition();
        wrong_resetUnmarked();
        wrong_resetAfterClear();
        wrong_flip();
        System.out.println("DONE");
    }

    public static void initial() {
        Buffer b = ByteBuffer.allocate(10);
        //@ check b.position() == 0 && b.limit() == 10 && b.capacity() == 10;
        //@ check b.remaining() == 10 && b.hasRemaining();
        //@ check !b.isReadOnly() && b.hasArray();
    }

    public static void markAndReset() {
        Buffer b = ByteBuffer.allocate(10);
        b.position(3);
        b.mark();
        b.position(7);
        b.reset();
        //@ check b.position() == 3;
    }

    public static void markKept() {
        Buffer b = ByteBuffer.allocate(10);
        b.position(3);
        b.mark();
        b.position(3);
        b.limit(3);
        b.reset();
        //@ check b.position() == 3;
    }

    public static void limitLowersPosition() {
        Buffer b = ByteBuffer.allocate(10);
        b.position(5);
        b.limit(2);
        //@ check b.position() == 2 && b.limit() == 2;
        //@ check b.remaining() == 0 && !b.hasRemaining();
    }

    public static void limitKeepsPosition() {
        Buffer b = ByteBuffer.allocate(10);
        b.position(5);
        b.limit(7);
        //@ check b.position() == 5 && b.limit() == 7;
    }

    public static void clear() {
        Buffer b = ByteBuffer.allocate(10);
        b.position(5);
        b.limit(7);
        b.clear();
        //@ check b.position() == 0 && b.limit() == 10;
    }

    public static void flip() {
        Buffer b = ByteBuffer.allocate(10);
        b.position(5);
        b.flip();
        //@ check b.position() == 0 && b.limit() == 5;
    }

    public static void rewind() {
        Buffer b = ByteBuffer.allocate(10);
        b.position(5);
        b.limit(7);
        b.rewind();
        //@ check b.position() == 0 && b.limit() == 7;
    }

    public static void resetUnmarked() {
        Buffer b = ByteBuffer.allocate(10);
        boolean threw = false;
        try { b.reset(); } catch (InvalidMarkException e) { threw = true; }
        //@ check threw;
    }

    public static void resetAfterPosition() {
        Buffer b = ByteBuffer.allocate(10);
        b.position(3);
        b.mark();
        b.position(1);
        boolean threw = false;
        try { b.reset(); } catch (InvalidMarkException e) { threw = true; }
        //@ check threw;
    }

    public static void resetAfterLimit() {
        Buffer b = ByteBuffer.allocate(10);
        b.position(3);
        b.mark();
        b.limit(1);
        boolean threw = false;
        try { b.reset(); } catch (InvalidMarkException e) { threw = true; }
        //@ check threw;
    }

    public static void resetAfterClear() {
        Buffer b = ByteBuffer.allocate(10);
        b.mark();
        b.clear();
        boolean threw = false;
        try { b.reset(); } catch (InvalidMarkException e) { threw = true; }
        //@ check threw;
    }

    public static void resetAfterFlip() {
        Buffer b = ByteBuffer.allocate(10);
        b.mark();
        b.flip();
        boolean threw = false;
        try { b.reset(); } catch (InvalidMarkException e) { threw = true; }
        //@ check threw;
    }

    public static void resetAfterRewind() {
        Buffer b = ByteBuffer.allocate(10);
        b.mark();
        b.rewind();
        boolean threw = false;
        try { b.reset(); } catch (InvalidMarkException e) { threw = true; }
        //@ check threw;
    }

    public static void wrong_positionBelowMark() {
        Buffer b = ByteBuffer.allocate(10);
        b.position(3);
        b.mark();
        b.position(1);
        //@ check false;
    }

    public static void wrong_limitKeepsPosition() {
        Buffer b = ByteBuffer.allocate(10);
        b.position(5);
        b.limit(2);
        //@ check b.position() == 5;
    }

    public static void wrong_resetUnmarked() {
        Buffer b = ByteBuffer.allocate(10);
        boolean threw = false;
        try { b.reset(); } catch (InvalidMarkException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_resetAfterClear() {
        Buffer b = ByteBuffer.allocate(10);
        b.mark();
        b.clear();
        boolean threw = false;
        try { b.reset(); } catch (InvalidMarkException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_flip() {
        Buffer b = ByteBuffer.allocate(10);
        b.position(5);
        b.flip();
        //@ check b.limit() == 10;
    }
}
