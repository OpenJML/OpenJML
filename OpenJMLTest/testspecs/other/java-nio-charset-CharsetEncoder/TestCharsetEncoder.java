import java.nio.charset.*;
import java.nio.*;

public class TestCharsetEncoder {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws CharacterCodingException {
        actions(Charset.forName("UTF-8").newEncoder());
        wrong_actions_1(Charset.forName("UTF-8").newEncoder());
        wrong_actions_2(Charset.forName("UTF-8").newEncoder());
        wrong_actions_3(Charset.forName("UTF-8").newEncoder());
        steps(Charset.forName("UTF-8").newEncoder());
        badFlush(Charset.forName("UTF-8").newEncoder());
        wrong_badFlush(Charset.forName("UTF-8").newEncoder());
        whole(Charset.forName("UTF-8").newEncoder());
        badReplacement(Charset.forName("UTF-8").newEncoder());
        wrong_badReplacement(Charset.forName("UTF-8").newEncoder());
        System.out.println("DONE");
    }

    public static void actions(CharsetEncoder e) throws CharacterCodingException {
        CharsetEncoder f = e.onMalformedInput(CodingErrorAction.IGNORE).onUnmappableCharacter(CodingErrorAction.REPLACE);
        //@ check f == e;
        CodingErrorAction a = e.malformedInputAction(), b = e.unmappableCharacterAction();
        //@ check a == CodingErrorAction.IGNORE & b == CodingErrorAction.REPLACE;
        e.reset();
        a = e.malformedInputAction();
        //@ check a == CodingErrorAction.IGNORE;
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

    public static void badReplacement(CharsetEncoder e) throws CharacterCodingException {
        boolean thrown = false;
        try { e.replaceWith(new byte[0]); } catch (IllegalArgumentException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_actions_1(CharsetEncoder e) throws CharacterCodingException {
        CharsetEncoder f = e.onMalformedInput(CodingErrorAction.IGNORE).onUnmappableCharacter(CodingErrorAction.REPLACE);
        //@ check f != e;
    }

    public static void wrong_actions_2(CharsetEncoder e) throws CharacterCodingException {
        CharsetEncoder f = e.onMalformedInput(CodingErrorAction.IGNORE).onUnmappableCharacter(CodingErrorAction.REPLACE);
        CodingErrorAction a = e.malformedInputAction(), b = e.unmappableCharacterAction();
        //@ check !(a == CodingErrorAction.IGNORE & b == CodingErrorAction.REPLACE);
    }

    public static void wrong_actions_3(CharsetEncoder e) throws CharacterCodingException {
        CharsetEncoder f = e.onMalformedInput(CodingErrorAction.IGNORE).onUnmappableCharacter(CodingErrorAction.REPLACE);
        CodingErrorAction a = e.malformedInputAction(), b = e.unmappableCharacterAction();
        e.reset();
        a = e.malformedInputAction();
        //@ check a != CodingErrorAction.IGNORE;
    }

    public static void wrong_badFlush(CharsetEncoder e) throws CharacterCodingException {
        e.reset();
        boolean thrown = false;
        try { e.flush(ByteBuffer.allocate(8)); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badReplacement(CharsetEncoder e) throws CharacterCodingException {
        boolean thrown = false;
        try { e.replaceWith(new byte[0]); } catch (IllegalArgumentException x) { thrown = true; }
        //@ check !thrown;
    }
}
