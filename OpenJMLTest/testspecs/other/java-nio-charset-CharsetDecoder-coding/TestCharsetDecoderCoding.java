import java.nio.charset.*;
import java.nio.*;

// Part of the test of java.nio.charset.CharsetDecoder, split because of its running time
public class TestCharsetDecoderCoding {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws CharacterCodingException {
        steps(Charset.forName("UTF-8").newDecoder());
        badFlush(Charset.forName("UTF-8").newDecoder());
        wrong_badFlush(Charset.forName("UTF-8").newDecoder());
        whole(Charset.forName("UTF-8").newDecoder());
        wrong_steps(Charset.forName("UTF-8").newDecoder());
        wrong_whole(Charset.forName("UTF-8").newDecoder());
        System.out.println("DONE");
    }

    public static void steps(CharsetDecoder e) throws CharacterCodingException {
        ByteBuffer in = ByteBuffer.wrap(new byte[]{ 65, 66 });
        CharBuffer out = CharBuffer.allocate(8);
        e.reset();
        CoderResult r = e.decode(in, out, true);
        r = e.flush(out);
        int p = out.position();
        //@ check p >= 0;
    }

    public static void badFlush(CharsetDecoder e) throws CharacterCodingException {
        e.reset();
        boolean thrown = false;
        try { e.flush(CharBuffer.allocate(8)); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void whole(CharsetDecoder e) throws CharacterCodingException {
        CharBuffer out = e.decode(ByteBuffer.wrap(new byte[]{ 65, 66 }));
        int p = out.position();
        //@ check p == 0;
        if (e.maxCharsPerByte() < 1) return;
        e.replaceWith("?");
        String s = e.replacement();
        //@ check s == "?";
    }

    public static void wrong_badFlush(CharsetDecoder e) throws CharacterCodingException {
        e.reset();
        boolean thrown = false;
        try { e.flush(CharBuffer.allocate(8)); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_steps(CharsetDecoder e) throws CharacterCodingException {
        CharBuffer out = CharBuffer.allocate(8);
        e.reset();
        CoderResult r = e.decode(ByteBuffer.wrap(new byte[]{ 65, 66 }), out, true);
        int p = out.position();
        //@ check p == 0;
    }

    public static void wrong_whole(CharsetDecoder e) throws CharacterCodingException {
        CharBuffer out = e.decode(ByteBuffer.wrap(new byte[]{ 65, 66 }));
        int n = out.limit();
        //@ check n == 1;
    }
}
