import java.nio.*;

// The exceptions thrown by CharBuffer methods; the rest of the tests are in java-nio-CharBuffer
// and java-nio-CharBuffer-append. In separate folders because of the time limit for a test
public class TestCharBufferExceptions {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        compareSelf(CharBuffer.allocate(2));
        badWrap(new char[2], 1, 2);
        badSlice(CharBuffer.allocate(2), 1, 2);
        putItself(CharBuffer.allocate(2));
        compactReadOnly(CharBuffer.allocate(2));
        badText(CharBuffer.wrap("ab"), 3);
        badCharAt(CharBuffer.wrap("ab"), 2);
        badWrapText("ab", 1, 3);
        readItself(CharBuffer.allocate(5));
        readIntoReadOnly(CharBuffer.allocate(5), CharBuffer.allocate(5));
        System.out.println("DONE");
    }

    public static void compareSelf(CharBuffer b) throws java.io.IOException {
        int i = b.compareTo(b);
        //@ check i == 0;
    }

    public static void badWrap(char[] a, int o, int n) throws java.io.IOException {
        if (o >= 0 && n >= 0 && n <= a.length - o) return;
        boolean t = false;
        try { CharBuffer b = CharBuffer.wrap(a, o, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void badSlice(CharBuffer b, int i, int n) throws java.io.IOException {
        if (i >= 0 && n >= 0 && n <= b.limit() - i) return;
        boolean t = false;
        try { CharBuffer c = b.slice(i, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void putItself(CharBuffer b) throws java.io.IOException {
        if (b.isReadOnly()) return;
        boolean t = false;
        try { b.put(b); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void compactReadOnly(CharBuffer b) throws java.io.IOException {
        CharBuffer c = b.asReadOnlyBuffer();
        boolean t = false;
        try { c.compact(); } catch (ReadOnlyBufferException e) { t = true; }
        //@ check t;
    }

    public static void badText(CharBuffer b, int j) throws java.io.IOException {
        if (j <= b.remaining()) return;
        boolean t = false;
        try { CharBuffer s = b.subSequence(0, j); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void badCharAt(CharBuffer b, int i) throws java.io.IOException {
        if (0 <= i && i < b.length()) return;
        boolean t = false;
        try { char c = b.charAt(i); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void badWrapText(String s, int i, int j) throws java.io.IOException {
        if (0 <= i && i <= j && j <= s.length()) return;
        boolean t = false;
        try { CharBuffer b = CharBuffer.wrap(s, i, j); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void readItself(CharBuffer b) throws java.io.IOException {
        //-RAC@ assume !b.isReadOnly() & b.remaining() > 0;
        boolean t = false;
        try { int n = b.read(b); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void readIntoReadOnly(CharBuffer b, CharBuffer c) throws java.io.IOException {
        CharBuffer d = c.asReadOnlyBuffer();
        //-RAC@ assume b.remaining() > 0 & d.remaining() > 0;
        boolean t = false;
        try { int n = b.read(d); } catch (ReadOnlyBufferException e) { t = true; }
        //@ check t;
    }
}
