import java.nio.*;

// The exceptions thrown by the append methods of CharBuffer; in a separate folder because of the time limit for a test
public class TestCharBufferAppend {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        badAppend(CharBuffer.allocate(12), "ab");
        appendReadOnly(CharBuffer.allocate(12), "ab");
        System.out.println("DONE");
    }

    public static void badAppend(CharBuffer b, String s) throws java.io.IOException {
        if (s.length() != 2 || b.remaining() < 10 || b.isReadOnly()) return;
        boolean t = false;
        try { b.append(s, 1, 3); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void appendReadOnly(CharBuffer b, String s) throws java.io.IOException {
        if (s.length() != 2 || b.remaining() < 10) return;
        CharBuffer c = b.asReadOnlyBuffer();
        boolean t0 = false;
        try { c.append(s); } catch (ReadOnlyBufferException e) { t0 = true; }
        boolean t1 = false;
        try { c.append(s, 0, 0); } catch (ReadOnlyBufferException e) { t1 = true; }
        boolean t2 = false;
        try { c.append('x'); } catch (ReadOnlyBufferException e) { t2 = true; }
        //@ check t0 & t1 & t2;
    }
}
