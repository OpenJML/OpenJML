import java.nio.charset.*;
import java.nio.*;

public class TestCharsetDecoder {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws CharacterCodingException {
        actions(Charset.forName("UTF-8").newDecoder());
        wrong_actions_1(Charset.forName("UTF-8").newDecoder());
        wrong_actions_2(Charset.forName("UTF-8").newDecoder());
        wrong_actions_3(Charset.forName("UTF-8").newDecoder());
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
        badRates(StandardCharsets.UTF_8);
        decodeAfterEnd(ended(), java.nio.ByteBuffer.allocate(1), java.nio.CharBuffer.allocate(9));
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static CharsetDecoder ended() {
        CharsetDecoder c = StandardCharsets.UTF_8.newDecoder();
        c.decode(java.nio.ByteBuffer.allocate(1), java.nio.CharBuffer.allocate(9), true);
        return c;
    }

    static class BadDecoder extends CharsetDecoder {
        //@ public behavior
        //@   recommends 0 < a & a <= m else IllegalArgumentException;
        //@   signals_only IllegalArgumentException;
        //@ pure
        public BadDecoder(Charset c, float a, float m) { super(c, a, m); }
        // inherits specs
        @org.jmlspecs.annotation.SkipEsc
        protected CoderResult decodeLoop(java.nio.ByteBuffer in, java.nio.CharBuffer out) { return CoderResult.UNDERFLOW; }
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

    public static void badRates(Charset c) throws CharacterCodingException {
        boolean t0 = false;
        try { CharsetDecoder d = new BadDecoder(c, 0.0f, 1.0f); } catch (IllegalArgumentException e) { t0 = true; }
        boolean t1 = false;
        try { CharsetDecoder e = new BadDecoder(c, 2.0f, 1.0f); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t0 & t1;
    }

    public static void decodeAfterEnd(CharsetDecoder c, java.nio.ByteBuffer i, java.nio.CharBuffer o) throws CharacterCodingException {
        if (o.isReadOnly()) return;
        //-RAC@ assume c.state == 2;
        boolean t = false;
        try { CoderResult r = c.decode(i, o, false); } catch (IllegalStateException e) { t = true; }
        //@ check t;
    }
}
