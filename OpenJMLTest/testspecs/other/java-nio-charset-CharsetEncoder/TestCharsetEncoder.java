import java.nio.charset.*;
import java.nio.*;

public class TestCharsetEncoder {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws CharacterCodingException {
        actions(Charset.forName("UTF-8").newEncoder());
        wrong_actions_1(Charset.forName("UTF-8").newEncoder());
        wrong_actions_2(Charset.forName("UTF-8").newEncoder());
        wrong_actions_3(Charset.forName("UTF-8").newEncoder());
        badReplacement(Charset.forName("UTF-8").newEncoder());
        wrong_badReplacement(Charset.forName("UTF-8").newEncoder());
        query(StandardCharsets.UTF_8.newEncoder());
        wrong_query_1(StandardCharsets.UTF_8.newEncoder());
        wrong_query_2(StandardCharsets.UTF_8.newEncoder());
        wrong_query_3(StandardCharsets.UTF_8.newEncoder());
        wrong_query_4(StandardCharsets.UTF_8.newEncoder());
        subclass(StandardCharsets.UTF_8);
        wrong_subclass(StandardCharsets.UTF_8);
        callProtected(new MyEncoder(StandardCharsets.UTF_8));
        wrong_callProtected(new MyEncoder(StandardCharsets.UTF_8));
        callOthers(new MyEncoder(StandardCharsets.UTF_8));
        wrong_callOthers(new MyEncoder(StandardCharsets.UTF_8));
        subclassReplacement(StandardCharsets.UTF_8);
        wrong_subclassReplacement(StandardCharsets.UTF_8);
        badRates(StandardCharsets.UTF_8);
        encodeAfterEnd(ended(), java.nio.CharBuffer.allocate(1), java.nio.ByteBuffer.allocate(9));
        canEncodeAfterEnd(ended(), "a");
        System.out.println("DONE");
    }

    static class BadEncoder extends CharsetEncoder {
        //@ public behavior
        //@   recommends 0 < a & a <= m else IllegalArgumentException;
        //@   signals_only IllegalArgumentException;
        //@ pure
        public BadEncoder(Charset c, float a, float m) { super(c, a, m); }
        // inherits specs
        @org.jmlspecs.annotation.SkipEsc
        protected CoderResult encodeLoop(java.nio.CharBuffer in, java.nio.ByteBuffer out) { return CoderResult.UNDERFLOW; }
    }
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static CharsetEncoder ended() {
        CharsetEncoder c = StandardCharsets.UTF_8.newEncoder();
        c.encode(java.nio.CharBuffer.allocate(1), java.nio.ByteBuffer.allocate(9), true);
        return c;
    }

    // Calls the abstract method
    abstract static class Caller extends CharsetEncoder {
        public Caller(Charset c) { super(c, 1.0f, 1.0f); }

        public void callLoop() {
            CoderResult r = encodeLoop(CharBuffer.allocate(2), ByteBuffer.allocate(2));
            //@ check r != null;
        }
    }

    static class MyEncoder extends CharsetEncoder {
        //@ public behavior
        //@   ensures charset() == c;
        //@   signals_only IllegalArgumentException;
        public MyEncoder(Charset c) { super(c, 1.0f, 1.0f); }

        //@ public behavior
        //@   ensures charset() == c;
        //@   requires replacement.length == 1;
        //@   signals_only IllegalArgumentException;
        public MyEncoder(Charset c, byte[] replacement) { super(c, 1.0f, 1.0f, replacement); }

        protected CoderResult encodeLoop(CharBuffer in, ByteBuffer out) { return CoderResult.UNDERFLOW; }

        // Calls the methods that subclasses can override
        public void callLoop() { CoderResult r = encodeLoop(CharBuffer.allocate(2), ByteBuffer.allocate(2)); }

        public void callReplace(byte[] replacement) { implReplaceWith(replacement); }

        public void callReset() { implReset(); }

        public void callOthers(CodingErrorAction a) {
            CoderResult f = implFlush(ByteBuffer.allocate(2));
            implOnMalformedInput(a);
            implOnUnmappableCharacter(a);
        }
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

    public static void wrong_badReplacement(CharsetEncoder e) throws CharacterCodingException {
        boolean thrown = false;
        try { e.replaceWith(new byte[0]); } catch (IllegalArgumentException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void query(CharsetEncoder e) throws CharacterCodingException {
        Charset c = e.charset();
        //@ check c == e.charset();
        float a = e.averageBytesPerChar();
        //@ check a > 0;
        float m = e.maxBytesPerChar();
        //@ check m > 0;
        byte[] r = e.replacement();
        //@ check r != null;
        boolean b = e.isLegalReplacement(r);
        b = e.reset().canEncode("ab");
    }

    public static void subclass(Charset c) throws CharacterCodingException {
        MyEncoder e = new MyEncoder(c);
        Charset d = e.charset();
        //@ check d == c;
    }

    public static void callProtected(MyEncoder e) throws CharacterCodingException {
        e.callLoop();
        e.callReplace(new byte[]{ 65 });
        e.callReset();
        //@ check e != null;
    }

    public static void callOthers(MyEncoder e) throws CharacterCodingException {
        e.callOthers(CodingErrorAction.IGNORE);
        //@ check e != null;
    }

    public static void subclassReplacement(Charset c) throws CharacterCodingException {
        MyEncoder e = new MyEncoder(c, new byte[]{ 65 });
        Charset d = e.charset();
        //@ check d == c;
    }

    public static void wrong_query_1(CharsetEncoder e) throws CharacterCodingException {
        Charset c = e.charset();
        //@ check c != e.charset();
    }

    public static void wrong_query_2(CharsetEncoder e) throws CharacterCodingException {
        Charset c = e.charset();
        float a = e.averageBytesPerChar();
        //@ check !(a > 0);
    }

    public static void wrong_query_3(CharsetEncoder e) throws CharacterCodingException {
        Charset c = e.charset();
        float a = e.averageBytesPerChar();
        float m = e.maxBytesPerChar();
        //@ check !(m > 0);
    }

    public static void wrong_query_4(CharsetEncoder e) throws CharacterCodingException {
        Charset c = e.charset();
        float a = e.averageBytesPerChar();
        float m = e.maxBytesPerChar();
        byte[] r = e.replacement();
        //@ check r == null;
    }

    public static void wrong_subclass(Charset c) throws CharacterCodingException {
        MyEncoder e = new MyEncoder(c);
        Charset d = e.charset();
        //@ check d != c;
    }

    public static void wrong_callProtected(MyEncoder e) throws CharacterCodingException {
        e.callLoop();
        e.callReplace(new byte[]{ 65 });
        e.callReset();
        //@ check e == null;
    }

    public static void wrong_callOthers(MyEncoder e) throws CharacterCodingException {
        e.callOthers(CodingErrorAction.IGNORE);
        //@ check e == null;
    }

    public static void wrong_subclassReplacement(Charset c) throws CharacterCodingException {
        MyEncoder e = new MyEncoder(c, new byte[]{ 65 });
        Charset d = e.charset();
        //@ check d != c;
    }

    public static void badRates(Charset c) throws CharacterCodingException {
        boolean t0 = false;
        try { CharsetEncoder d = new BadEncoder(c, 0.0f, 1.0f); } catch (IllegalArgumentException e) { t0 = true; }
        boolean t1 = false;
        try { CharsetEncoder e = new BadEncoder(c, 2.0f, 1.0f); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t0 & t1;
    }

    public static void encodeAfterEnd(CharsetEncoder c, java.nio.CharBuffer i, java.nio.ByteBuffer o) throws CharacterCodingException {
        if (o.isReadOnly()) return;
        //-RAC@ assume c.state == 2;
        boolean t = false;
        try { CoderResult r = c.encode(i, o, false); } catch (IllegalStateException e) { t = true; }
        //@ check t;
    }

    public static void canEncodeAfterEnd(CharsetEncoder c, String s) throws CharacterCodingException {
        //-RAC@ assume c.state == 2;
        boolean t = false;
        try { boolean b = c.canEncode(s); } catch (IllegalStateException e) { t = true; }
        //@ check t;
    }
}
