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
        duplicateAny(ByteBuffer.allocate(5));
        wrong_duplicateAny(ByteBuffer.allocate(5));
        sliceAny(ByteBuffer.allocate(5));
        wrong_sliceAny(ByteBuffer.allocate(5));
        sliceRangeAny(ByteBuffer.allocate(5));
        wrong_sliceRangeAny(ByteBuffer.allocate(5));
        badSliceRange(ByteBuffer.allocate(5));
        wrong_badSliceRange(ByteBuffer.allocate(5));
        backing(ByteBuffer.allocate(5));
        wrong_backing_1(ByteBuffer.allocate(5));
        wrong_backing_2(ByteBuffer.allocate(5));
        noArray(ByteBuffer.allocate(5).asReadOnlyBuffer());
        wrong_noArray(ByteBuffer.allocate(5).asReadOnlyBuffer());
        noArrayOffset(ByteBuffer.allocate(5).asReadOnlyBuffer());
        wrong_noArrayOffset(ByteBuffer.allocate(5).asReadOnlyBuffer());
        arrayReadOnly();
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

    public static void duplicateAny(Buffer b) throws Exception {
        Buffer d = b.duplicate();
        //@ check d != b & d.position() == b.position() & d.limit() == b.limit();
        boolean direct = b.isDirect();
    }

    public static void sliceAny(Buffer b) throws Exception {
        Buffer s = b.slice();
        //@ check s != b & s.position() == 0 & s.capacity() == b.remaining();
    }

    public static void sliceRangeAny(Buffer b) throws Exception {
        int n = b.limit();
        Buffer t = b.slice(0, n);
        //@ check t.capacity() == n;
    }

    public static void badSliceRange(Buffer b) throws Exception {
        boolean thrown = false;
        int n = b.limit();
        try { b.slice(n, 1); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void backing(Buffer b) throws Exception {
        if (!b.hasArray()) return;
        Object a = b.array();
        //@ check a != null;
        int k = b.arrayOffset();
        //@ check k == b.arrayOffset();
    }

    public static void noArray(Buffer b) throws Exception {
        //@ assume !b.hasArray();
        boolean thrown = false;
        try { b.array(); } catch (UnsupportedOperationException e) { thrown = true; }
        //@ check thrown;
    }

    public static void noArrayOffset(Buffer b) throws Exception {
        //@ assume !b.hasArray();
        boolean thrown = false;
        try { b.arrayOffset(); } catch (UnsupportedOperationException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_duplicateAny(Buffer b) throws Exception {
        Buffer d = b.duplicate();
        //@ check !(d != b & d.position() == b.position() & d.limit() == b.limit());
        boolean direct = b.isDirect();
    }

    public static void wrong_sliceAny(Buffer b) throws Exception {
        Buffer s = b.slice();
        //@ check !(s != b & s.position() == 0 & s.capacity() == b.remaining());
    }

    public static void wrong_sliceRangeAny(Buffer b) throws Exception {
        int n = b.limit();
        Buffer t = b.slice(0, n);
        //@ check t.capacity() != n;
    }

    public static void wrong_badSliceRange(Buffer b) throws Exception {
        boolean thrown = false;
        int n = b.limit();
        try { b.slice(n, 1); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_backing_1(Buffer b) throws Exception {
        if (!b.hasArray()) return;
        Object a = b.array();
        //@ check a == null;
    }

    public static void wrong_backing_2(Buffer b) throws Exception {
        if (!b.hasArray()) return;
        Object a = b.array();
        int k = b.arrayOffset();
        //@ check k != b.arrayOffset();
    }

    public static void wrong_noArray(Buffer b) throws Exception {
        //@ assume !b.hasArray();
        boolean thrown = false;
        try { b.array(); } catch (UnsupportedOperationException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_noArrayOffset(Buffer b) throws Exception {
        //@ assume !b.hasArray();
        boolean thrown = false;
        try { b.arrayOffset(); } catch (UnsupportedOperationException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void arrayReadOnly() throws Exception {
        Buffer b = IntBuffer.allocate(2).asReadOnlyBuffer();
        boolean t0 = false;
        try { Object a = b.array(); } catch (UnsupportedOperationException e) { t0 = true; }
        boolean t1 = false;
        try { int o = b.arrayOffset(); } catch (UnsupportedOperationException e) { t1 = true; }
        //@ check t0 & t1;
    }
}
