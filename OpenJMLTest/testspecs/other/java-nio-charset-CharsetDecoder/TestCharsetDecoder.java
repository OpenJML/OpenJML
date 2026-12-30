import java.nio.charset.*;
import java.nio.*;

public class TestCharsetDecoder {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws CharacterCodingException {
        actions(Charset.forName("UTF-8").newDecoder());
        wrong_actions_1(Charset.forName("UTF-8").newDecoder());
        wrong_actions_2(Charset.forName("UTF-8").newDecoder());
        wrong_actions_3(Charset.forName("UTF-8").newDecoder());
        steps(Charset.forName("UTF-8").newDecoder());
        badFlush(Charset.forName("UTF-8").newDecoder());
        wrong_badFlush(Charset.forName("UTF-8").newDecoder());
        whole(Charset.forName("UTF-8").newDecoder());
        System.out.println("DONE");
    }

    public static void actions(CharsetDecoder e) throws CharacterCodingException {
        CharsetDecoder f = e.onMalformedInput(CodingErrorAction.IGNORE).onUnmappableCharacter(CodingErrorAction.REPLACE);
        //@ check f == e;
        CodingErrorAction a = e.malformedInputAction(), b = e.unmappableCharacterAction();
        //@ check a == CodingErrorAction.IGNORE & b == CodingErrorAction.REPLACE;
        e.reset();
        a = e.malformedInputAction();
        //@ check a == CodingErrorAction.IGNORE;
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

    public static void wrong_actions_1(CharsetDecoder e) throws CharacterCodingException {
        CharsetDecoder f = e.onMalformedInput(CodingErrorAction.IGNORE).onUnmappableCharacter(CodingErrorAction.REPLACE);
        //@ check f != e;
    }

    public static void wrong_actions_2(CharsetDecoder e) throws CharacterCodingException {
        CharsetDecoder f = e.onMalformedInput(CodingErrorAction.IGNORE).onUnmappableCharacter(CodingErrorAction.REPLACE);
        CodingErrorAction a = e.malformedInputAction(), b = e.unmappableCharacterAction();
        //@ check !(a == CodingErrorAction.IGNORE & b == CodingErrorAction.REPLACE);
    }

    public static void wrong_actions_3(CharsetDecoder e) throws CharacterCodingException {
        CharsetDecoder f = e.onMalformedInput(CodingErrorAction.IGNORE).onUnmappableCharacter(CodingErrorAction.REPLACE);
        CodingErrorAction a = e.malformedInputAction(), b = e.unmappableCharacterAction();
        e.reset();
        a = e.malformedInputAction();
        //@ check a != CodingErrorAction.IGNORE;
    }

    public static void wrong_badFlush(CharsetDecoder e) throws CharacterCodingException {
        e.reset();
        boolean thrown = false;
        try { e.flush(CharBuffer.allocate(8)); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }
}
