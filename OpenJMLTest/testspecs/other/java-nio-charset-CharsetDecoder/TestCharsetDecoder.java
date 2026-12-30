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
        query(StandardCharsets.UTF_8.newDecoder());
        wrong_query_1(StandardCharsets.UTF_8.newDecoder());
        wrong_query_2(StandardCharsets.UTF_8.newDecoder());
        detection(StandardCharsets.UTF_8.newDecoder());
        wrong_detection_1(StandardCharsets.UTF_8.newDecoder());
        wrong_detection_2(StandardCharsets.UTF_8.newDecoder());
        subclass(StandardCharsets.UTF_8);
        wrong_subclass(StandardCharsets.UTF_8);
        callProtected(new MyDecoder(StandardCharsets.UTF_8));
        wrong_callProtected(new MyDecoder(StandardCharsets.UTF_8));
        callOthers(new MyDecoder(StandardCharsets.UTF_8));
        wrong_callOthers(new MyDecoder(StandardCharsets.UTF_8));
        System.out.println("DONE");
    }

    // Calls the abstract method
    abstract static class Caller extends CharsetDecoder {
        public Caller(Charset c) { super(c, 1.0f, 1.0f); }

        public void callLoop() {
            CoderResult r = decodeLoop(ByteBuffer.allocate(2), CharBuffer.allocate(2));
            //@ check r != null;
        }
    }

    static class MyDecoder extends CharsetDecoder {
        //@ public behavior
        //@   ensures charset() == c;
        //@   signals_only IllegalArgumentException;
        public MyDecoder(Charset c) { super(c, 1.0f, 1.0f); }

        protected CoderResult decodeLoop(ByteBuffer in, CharBuffer out) { return CoderResult.UNDERFLOW; }

        // Calls the methods that subclasses can override
        public void callLoop() { CoderResult r = decodeLoop(ByteBuffer.allocate(2), CharBuffer.allocate(2)); }

        public void callReplace(String replacement) { implReplaceWith(replacement); }

        public void callReset() { implReset(); }

        public void callOthers(CodingErrorAction a) {
            CoderResult f = implFlush(CharBuffer.allocate(2));
            implOnMalformedInput(a);
            implOnUnmappableCharacter(a);
        }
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

    public static void query(CharsetDecoder e) throws CharacterCodingException {
        Charset c = e.charset();
        //@ check c == e.charset();
        float a = e.averageCharsPerByte();
        //@ check a > 0;
    }

    public static void detection(CharsetDecoder e) throws CharacterCodingException {
        if (e.isAutoDetecting()) return;
        boolean thrown = false;
        try { e.isCharsetDetected(); } catch (UnsupportedOperationException x) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { e.detectedCharset(); } catch (UnsupportedOperationException x) { thrown = true; }
        //@ check thrown;
    }

    public static void subclass(Charset c) throws CharacterCodingException {
        MyDecoder e = new MyDecoder(c);
        Charset d = e.charset();
        //@ check d == c;
    }

    public static void callProtected(MyDecoder e) throws CharacterCodingException {
        e.callLoop();
        e.callReplace("?");
        e.callReset();
        //@ check e != null;
    }

    public static void callOthers(MyDecoder e) throws CharacterCodingException {
        e.callOthers(CodingErrorAction.IGNORE);
        //@ check e != null;
    }

    public static void wrong_query_1(CharsetDecoder e) throws CharacterCodingException {
        Charset c = e.charset();
        //@ check c != e.charset();
    }

    public static void wrong_query_2(CharsetDecoder e) throws CharacterCodingException {
        Charset c = e.charset();
        float a = e.averageCharsPerByte();
        //@ check !(a > 0);
    }

    public static void wrong_detection_1(CharsetDecoder e) throws CharacterCodingException {
        if (e.isAutoDetecting()) return;
        boolean thrown = false;
        try { e.isCharsetDetected(); } catch (UnsupportedOperationException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_detection_2(CharsetDecoder e) throws CharacterCodingException {
        if (e.isAutoDetecting()) return;
        boolean thrown = false;
        try { e.isCharsetDetected(); } catch (UnsupportedOperationException x) { thrown = true; }
        thrown = false;
        try { e.detectedCharset(); } catch (UnsupportedOperationException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_subclass(Charset c) throws CharacterCodingException {
        MyDecoder e = new MyDecoder(c);
        Charset d = e.charset();
        //@ check d != c;
    }

    public static void wrong_callProtected(MyDecoder e) throws CharacterCodingException {
        e.callLoop();
        e.callReplace("?");
        e.callReset();
        //@ check e == null;
    }

    public static void wrong_callOthers(MyDecoder e) throws CharacterCodingException {
        e.callOthers(CodingErrorAction.IGNORE);
        //@ check e == null;
    }

}
