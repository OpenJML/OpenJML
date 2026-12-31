import java.nio.charset.*;
import java.nio.*;

// Part of the test of java.nio.charset.CharsetEncoder, split because of its running time
public class TestCharsetEncoderCoding {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws CharacterCodingException {
        steps(Charset.forName("UTF-8").newEncoder());
        badFlush(Charset.forName("UTF-8").newEncoder());
        wrong_badFlush(Charset.forName("UTF-8").newEncoder());
        whole(Charset.forName("UTF-8").newEncoder());
        wrong_steps(Charset.forName("UTF-8").newEncoder());
        wrong_whole(Charset.forName("UTF-8").newEncoder());
        System.out.println("DONE");
    }

    public static void steps(CharsetEncoder e) throws CharacterCodingException {
        CharBuffer in = CharBuffer.wrap("ab");
        ByteBuffer out = ByteBuffer.allocate(8);
        e.reset();
        CoderResult r = e.encode(in, out, true);
        r = e.flush(out);
        int p = out.position();
        //@ check p >= 0;
    }

    public static void badFlush(CharsetEncoder e) throws CharacterCodingException {
        e.reset();
        boolean thrown = false;
        try { e.flush(ByteBuffer.allocate(8)); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void whole(CharsetEncoder e) throws CharacterCodingException {
        ByteBuffer out = e.encode(CharBuffer.wrap("ab"));
        int p = out.position();
        //@ check p == 0;
        boolean b = e.reset().canEncode('a');
    }

    public static void wrong_badFlush(CharsetEncoder e) throws CharacterCodingException {
        e.reset();
        boolean thrown = false;
        try { e.flush(ByteBuffer.allocate(8)); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_steps(CharsetEncoder e) throws CharacterCodingException {
        ByteBuffer out = ByteBuffer.allocate(8);
        e.reset();
        CoderResult r = e.encode(CharBuffer.wrap("ab"), out, true);
        int p = out.position();
        //@ check p == 0;
    }

    public static void wrong_whole(CharsetEncoder e) throws CharacterCodingException {
        ByteBuffer out = e.encode(CharBuffer.wrap("ab"));
        int n = out.limit();
        //@ check n == 1;
    }
}
