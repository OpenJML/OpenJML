import java.nio.*;

// Part of the test of java.nio.CharBuffer, split because of its running time
public class TestCharBufferOperations {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        markReset();
        wrong_markReset_1();
        wrong_markReset_2();
        limitClear();
        wrong_limitClear_1();
        wrong_limitClear_2();
        wrong_limitClear_3();
        limitAny(CharBuffer.allocate(6), 4);
        wrong_limitAny_1(CharBuffer.allocate(6), 4);
        wrong_limitAny_2(CharBuffer.allocate(6), 4);
        wholeArrays();
        wrong_wholeArrays_1();
        wrong_wholeArrays_2();
        wrong_wholeArrays_3();
        putGetAny(CharBuffer.allocate(6), 'g', 3);
        wrong_putGetAny(CharBuffer.allocate(6), 'g', 3);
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

    public static void markReset() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(6);
        b.position(2);
        CharBuffer r = b.mark();
        //@ check r == b;
        b.position(5);
        r = b.reset();
        //@ check r == b & b.position() == 2 & b.limit() == 6;
    }

    public static void limitClear() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(6);
        b.position(3);
        CharBuffer r = b.limit(2);
        //@ check r == b & b.position() == 2 & b.limit() == 2;
        r = b.rewind();
        //@ check r == b & b.position() == 0 & b.limit() == 2;
        b.position(1);
        r = b.clear();
        //@ check r == b & b.position() == 0 & b.limit() == 6;
    }

    public static void limitAny(CharBuffer b, int n) throws java.io.IOException {
        if (n < 0 || n > b.capacity()) return;
        int p = b.position();
        b.limit(n);
        //@ check b.limit() == n;
        //@ check b.position() == (p > n ? n : p);
    }

    public static void wholeArrays() throws java.io.IOException {
        char[] a = new char[]{'a', 'b', 'c', 'd', 'e'};
        CharBuffer b = CharBuffer.wrap(a);
        b.position(1);
        CharBuffer r = b.put(new char[]{'h', 'i'});
        //@ check r == b & a[0] == 'a' & a[1] == 'h' & a[2] == 'i' & a[3] == 'd' & b.position() == 3;
        r = b.put(3, new char[]{'f'});
        //@ check r == b & b.position() == 3 & a[2] == 'i' & a[3] == 'f' & a[4] == 'e';
        char[] d = new char[2];
        r = b.get(2, d);
        //@ check r == b & b.position() == 3 & d[0] == 'i' & d[1] == 'f';
    }

    public static void putGetAny(CharBuffer b, char x, int i) throws java.io.IOException {
        if (b.isReadOnly() || i < 0 || i >= b.limit()) return;
        b.put(i, new char[]{x});
        char[] d = new char[1];
        b.get(i, d);
        //@ check d[0] == x;
    }

    public static void arrayOffset() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(6);
        b.position(2);
        CharBuffer s = b.slice();
        int n = b.arrayOffset(), k = s.arrayOffset();
        //@ check n == 0;
        //@ check k == 2;
    }

    public static void badPut() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(3);
        boolean thrown = false;
        try { b.put(new char[4]); } catch (BufferOverflowException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badPutAt() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(3);
        boolean thrown = false;
        try { b.put(1, new char[3]); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badGetAt() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(3);
        boolean thrown = false;
        try { b.get(-1, new char[1]); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void noAccessibleArray() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(3).asReadOnlyBuffer();
        boolean thrown = false;
        try { b.arrayOffset(); } catch (UnsupportedOperationException e) { thrown = true; }
        //@ check thrown;
    }

    public static void resetUnmarked() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(3);
        boolean thrown = false;
        try { b.reset(); } catch (InvalidMarkException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_markReset_1() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(6);
        b.position(2);
        CharBuffer r = b.mark();
        //@ check r != b;
    }

    public static void wrong_markReset_2() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(6);
        b.position(2);
        CharBuffer r = b.mark();
        b.position(5);
        r = b.reset();
        //@ check !(r == b & b.position() == 2 & b.limit() == 6);
    }

    public static void wrong_limitClear_1() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(6);
        b.position(3);
        CharBuffer r = b.limit(2);
        //@ check !(r == b & b.position() == 2 & b.limit() == 2);
    }

    public static void wrong_limitClear_2() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(6);
        b.position(3);
        CharBuffer r = b.limit(2);
        r = b.rewind();
        //@ check !(r == b & b.position() == 0 & b.limit() == 2);
    }

    public static void wrong_limitClear_3() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(6);
        b.position(3);
        CharBuffer r = b.limit(2);
        r = b.rewind();
        b.position(1);
        r = b.clear();
        //@ check !(r == b & b.position() == 0 & b.limit() == 6);
    }

    public static void wrong_limitAny_1(CharBuffer b, int n) throws java.io.IOException {
        if (n < 0 || n > b.capacity()) return;
        int p = b.position();
        b.limit(n);
        //@ check b.limit() != n;
    }

    public static void wrong_limitAny_2(CharBuffer b, int n) throws java.io.IOException {
        if (n < 0 || n > b.capacity()) return;
        int p = b.position();
        b.limit(n);
        //@ check !(b.position() == (p > n ? n : p));
    }

    public static void wrong_wholeArrays_1() throws java.io.IOException {
        char[] a = new char[]{'a', 'b', 'c', 'd', 'e'};
        CharBuffer b = CharBuffer.wrap(a);
        b.position(1);
        CharBuffer r = b.put(new char[]{'h', 'i'});
        //@ check !(r == b & a[0] == 'a' & a[1] == 'h' & a[2] == 'i' & a[3] == 'd' & b.position() == 3);
    }

    public static void wrong_wholeArrays_2() throws java.io.IOException {
        char[] a = new char[]{'a', 'b', 'c', 'd', 'e'};
        CharBuffer b = CharBuffer.wrap(a);
        b.position(1);
        CharBuffer r = b.put(new char[]{'h', 'i'});
        r = b.put(3, new char[]{'f'});
        //@ check !(r == b & b.position() == 3 & a[2] == 'i' & a[3] == 'f' & a[4] == 'e');
    }

    public static void wrong_wholeArrays_3() throws java.io.IOException {
        char[] a = new char[]{'a', 'b', 'c', 'd', 'e'};
        CharBuffer b = CharBuffer.wrap(a);
        b.position(1);
        CharBuffer r = b.put(new char[]{'h', 'i'});
        r = b.put(3, new char[]{'f'});
        char[] d = new char[2];
        r = b.get(2, d);
        //@ check !(r == b & b.position() == 3 & d[0] == 'i' & d[1] == 'f');
    }

    public static void wrong_putGetAny(CharBuffer b, char x, int i) throws java.io.IOException {
        if (b.isReadOnly() || i < 0 || i >= b.limit()) return;
        b.put(i, new char[]{x});
        char[] d = new char[1];
        b.get(i, d);
        //@ check d[0] != x;
    }

    public static void wrong_arrayOffset_1() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(6);
        b.position(2);
        CharBuffer s = b.slice();
        int n = b.arrayOffset(), k = s.arrayOffset();
        //@ check n != 0;
    }

    public static void wrong_arrayOffset_2() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(6);
        b.position(2);
        CharBuffer s = b.slice();
        int n = b.arrayOffset(), k = s.arrayOffset();
        //@ check k != 2;
    }

    public static void wrong_badPut() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(3);
        boolean thrown = false;
        try { b.put(new char[4]); } catch (BufferOverflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badPutAt() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(3);
        boolean thrown = false;
        try { b.put(1, new char[3]); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badGetAt() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(3);
        boolean thrown = false;
        try { b.get(-1, new char[1]); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_noAccessibleArray() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(3).asReadOnlyBuffer();
        boolean thrown = false;
        try { b.arrayOffset(); } catch (UnsupportedOperationException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_resetUnmarked() throws java.io.IOException {
        CharBuffer b = CharBuffer.allocate(3);
        boolean thrown = false;
        try { b.reset(); } catch (InvalidMarkException e) { thrown = true; }
        //@ check !thrown;
    }
}
