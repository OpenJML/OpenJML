import java.nio.charset.*;

public class TestCoderResult {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws CharacterCodingException {
        underflow();
        wrong_underflow_1();
        wrong_underflow_2();
        wrong_underflow_3();
        overflow();
        wrong_overflow_1();
        wrong_overflow_2();
        wrong_overflow_3();
        malformed(7);
        wrong_malformed_1(7);
        wrong_malformed_2(7);
        wrong_malformed_3(7);
        wrong_malformed_4(7);
        wrong_malformed_5(7);
        unmappable(2);
        wrong_unmappable_1(2);
        wrong_unmappable_2(2);
        wrong_unmappable_3(2);
        wrong_unmappable_4(2);
        noLength();
        wrong_noLength();
        badLength();
        wrong_badLength();
        badLength2();
        wrong_badLength2();
        throwMalformed();
        wrong_throwMalformed();
        throwUnmappable();
        wrong_throwUnmappable();
        throwUnderflow();
        wrong_throwUnderflow();
        throwOverflow();
        wrong_throwOverflow();
        System.out.println("DONE");
    }

    public static void underflow() throws CharacterCodingException {
        CoderResult r = CoderResult.UNDERFLOW;
        //@ check r.isUnderflow();
        //@ check !r.isOverflow();
        //@ check !r.isError();
    }

    public static void overflow() throws CharacterCodingException {
        CoderResult r = CoderResult.OVERFLOW;
        //@ check r.isOverflow();
        //@ check !r.isUnderflow();
        //@ check !r.isError();
    }

    public static void malformed(int n) throws CharacterCodingException {
        //@ assume n > 0;
        CoderResult r = CoderResult.malformedForLength(n);
        //@ check r.isMalformed();
        //@ check !r.isUnmappable();
        //@ check r.isError();
        //@ check r.length() == n;
        String s = r.toString();
        //@ check s != null;
    }

    public static void unmappable(int n) throws CharacterCodingException {
        //@ assume n > 0;
        CoderResult r = CoderResult.unmappableForLength(n);
        //@ check r.isUnmappable();
        //@ check !r.isMalformed();
        //@ check r.isError();
        //@ check r.length() == n;
    }

    public static void noLength() throws CharacterCodingException {
        boolean thrown = false;
        try { CoderResult.UNDERFLOW.length(); } catch (UnsupportedOperationException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badLength() throws CharacterCodingException {
        boolean thrown = false;
        try { CoderResult.malformedForLength(0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badLength2() throws CharacterCodingException {
        boolean thrown = false;
        try { CoderResult.unmappableForLength(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void throwMalformed() throws CharacterCodingException {
        int n = 0;
        try { CoderResult.malformedForLength(3).throwException(); } catch (MalformedInputException e) { n = e.getInputLength(); }
        //@ check n == 3;
    }

    public static void throwUnmappable() throws CharacterCodingException {
        int n = 0;
        try { CoderResult.unmappableForLength(4).throwException(); } catch (UnmappableCharacterException e) { n = e.getInputLength(); }
        //@ check n == 4;
    }

    public static void throwUnderflow() throws CharacterCodingException {
        boolean thrown = false;
        try { CoderResult.UNDERFLOW.throwException(); } catch (java.nio.BufferUnderflowException e) { thrown = true; }
        //@ check thrown;
    }

    public static void throwOverflow() throws CharacterCodingException {
        boolean thrown = false;
        try { CoderResult.OVERFLOW.throwException(); } catch (java.nio.BufferOverflowException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_underflow_1() throws CharacterCodingException {
        CoderResult r = CoderResult.UNDERFLOW;
        //@ check !r.isUnderflow();
    }

    public static void wrong_underflow_2() throws CharacterCodingException {
        CoderResult r = CoderResult.UNDERFLOW;
        //@ check r.isOverflow();
    }

    public static void wrong_underflow_3() throws CharacterCodingException {
        CoderResult r = CoderResult.UNDERFLOW;
        //@ check r.isError();
    }

    public static void wrong_overflow_1() throws CharacterCodingException {
        CoderResult r = CoderResult.OVERFLOW;
        //@ check !r.isOverflow();
    }

    public static void wrong_overflow_2() throws CharacterCodingException {
        CoderResult r = CoderResult.OVERFLOW;
        //@ check r.isUnderflow();
    }

    public static void wrong_overflow_3() throws CharacterCodingException {
        CoderResult r = CoderResult.OVERFLOW;
        //@ check r.isError();
    }

    public static void wrong_malformed_1(int n) throws CharacterCodingException {
        //@ assume n > 0;
        CoderResult r = CoderResult.malformedForLength(n);
        //@ check !r.isMalformed();
    }

    public static void wrong_malformed_2(int n) throws CharacterCodingException {
        //@ assume n > 0;
        CoderResult r = CoderResult.malformedForLength(n);
        //@ check r.isUnmappable();
    }

    public static void wrong_malformed_3(int n) throws CharacterCodingException {
        //@ assume n > 0;
        CoderResult r = CoderResult.malformedForLength(n);
        //@ check !r.isError();
    }

    public static void wrong_malformed_4(int n) throws CharacterCodingException {
        //@ assume n > 0;
        CoderResult r = CoderResult.malformedForLength(n);
        //@ check r.length() != n;
    }

    public static void wrong_malformed_5(int n) throws CharacterCodingException {
        //@ assume n > 0;
        CoderResult r = CoderResult.malformedForLength(n);
        String s = r.toString();
        //@ check s == null;
    }

    public static void wrong_unmappable_1(int n) throws CharacterCodingException {
        //@ assume n > 0;
        CoderResult r = CoderResult.unmappableForLength(n);
        //@ check !r.isUnmappable();
    }

    public static void wrong_unmappable_2(int n) throws CharacterCodingException {
        //@ assume n > 0;
        CoderResult r = CoderResult.unmappableForLength(n);
        //@ check r.isMalformed();
    }

    public static void wrong_unmappable_3(int n) throws CharacterCodingException {
        //@ assume n > 0;
        CoderResult r = CoderResult.unmappableForLength(n);
        //@ check !r.isError();
    }

    public static void wrong_unmappable_4(int n) throws CharacterCodingException {
        //@ assume n > 0;
        CoderResult r = CoderResult.unmappableForLength(n);
        //@ check r.length() != n;
    }

    public static void wrong_noLength() throws CharacterCodingException {
        boolean thrown = false;
        try { CoderResult.UNDERFLOW.length(); } catch (UnsupportedOperationException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badLength() throws CharacterCodingException {
        boolean thrown = false;
        try { CoderResult.malformedForLength(0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badLength2() throws CharacterCodingException {
        boolean thrown = false;
        try { CoderResult.unmappableForLength(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_throwMalformed() throws CharacterCodingException {
        int n = 0;
        try { CoderResult.malformedForLength(3).throwException(); } catch (MalformedInputException e) { n = e.getInputLength(); }
        //@ check n != 3;
    }

    public static void wrong_throwUnmappable() throws CharacterCodingException {
        int n = 0;
        try { CoderResult.unmappableForLength(4).throwException(); } catch (UnmappableCharacterException e) { n = e.getInputLength(); }
        //@ check n != 4;
    }

    public static void wrong_throwUnderflow() throws CharacterCodingException {
        boolean thrown = false;
        try { CoderResult.UNDERFLOW.throwException(); } catch (java.nio.BufferUnderflowException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_throwOverflow() throws CharacterCodingException {
        boolean thrown = false;
        try { CoderResult.OVERFLOW.throwException(); } catch (java.nio.BufferOverflowException e) { thrown = true; }
        //@ check !thrown;
    }
}
