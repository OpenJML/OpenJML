// Client test of the specifications of java.lang.StringBuffer
public class TestStringBuffer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        constructors();
        negativeSize();
        appendString();
        appendNullString();
        appendNullStringBuffer();
        appendNullSequence();
        appendNullObject();
        appendSelf();
        appendSequenceRange();
        appendNullSequenceRange();
        appendSequenceBadRange();
        appendArray();
        appendNullArray();
        appendArrayRange();
        appendArrayBadRange();
        appendNullArrayRange();
        appendChar();
        appendPrimitives();
        appendCodePoint();
        appendBadCodePoint();
        ensureCapacity();
        reverse();
        reverseFirst();
        reverseLast();
        reversePairHigh();
        reversePairLow();
        reverseUnpaired();
        edits();
        tostring();
        wrong_append();
        wrong_appendNullString();
        wrong_appendSelf();
        wrong_appendSequenceRange();
        wrong_appendArray();
        wrong_appendArrayRange();
        wrong_appendCodePoint();
        wrong_reverse();
        wrong_ensureCapacity();
        wrong_appendCapacity();
        wrong_appendSequenceBadRange();
        wrong_appendNullArray();
        wrong_appendArrayBadRange();
        wrong_appendBadCodePoint();
        wrong_negativeSize();
        System.out.println("DONE");
    }

    public static void constructors() {
        StringBuffer a = new StringBuffer();
        //@ check a.length() == 0;
        StringBuffer b = new StringBuffer(5);
        //@ check b.length() == 0 && b.capacity() >= 5;
        StringBuffer c = new StringBuffer("ab");
        //@ check c.length() == 2 && c.charAt(1) == 'b';
    }

    public static void negativeSize() {
        boolean threw = false;
        try { new StringBuffer(-1); } catch (NegativeArraySizeException e) { threw = true; }
        //@ check threw;
    }

    public static void appendString() {
        StringBuffer sb = new StringBuffer("ab");
        StringBuffer r = sb.append("cd");
        //@ check r == sb && sb.length() == 4;
        //@ check sb.charAt(0) == 'a' && sb.charAt(3) == 'd';
    }

    public static void appendNullString() {
        StringBuffer sb = new StringBuffer("ab");
        sb.append((String)null);
        //@ check sb.length() == 6 && sb.charAt(2) == 'n';
    }

    public static void appendNullStringBuffer() {
        StringBuffer sb = new StringBuffer("ab");
        sb.append((StringBuffer)null);
        //@ check sb.length() == 6 && sb.charAt(2) == 'n';
    }

    public static void appendNullSequence() {
        StringBuffer sb = new StringBuffer("ab");
        sb.append((CharSequence)null);
        //@ check sb.length() == 6 && sb.charAt(2) == 'n';
    }

    public static void appendNullObject() {
        StringBuffer sb = new StringBuffer("ab");
        StringBuffer r = sb.append((Object)null);
        //@ check r == sb;
    }

    public static void appendSelf() {
        StringBuffer sb = new StringBuffer("ab");
        sb.append(sb);
        //@ check sb.length() == 4 && sb.charAt(2) == 'a';
    }

    public static void appendSequenceRange() {
        StringBuffer sb = new StringBuffer("ab");
        sb.append("wxyz", 1, 3);
        //@ check sb.length() == 4 && sb.charAt(2) == 'x' && sb.charAt(3) == 'y';
    }

    public static void appendNullSequenceRange() {
        StringBuffer sb = new StringBuffer("ab");
        sb.append((CharSequence)null, 1, 3);
        //@ check sb.length() == 4 && sb.charAt(2) == 'u';
    }

    public static void appendSequenceBadRange() {
        StringBuffer sb = new StringBuffer("ab");
        boolean threw = false;
        try { sb.append("abc", 2, 9); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw && sb.length() == 2;
    }

    public static void appendArray() {
        char[] a = { 'x', 'y', 'z' };
        StringBuffer sb = new StringBuffer("ab");
        sb.append(a);
        //@ check sb.length() == 5 && sb.charAt(1) == 'b' && sb.charAt(4) == 'z';
    }

    public static void appendNullArray() {
        boolean threw = false;
        try { new StringBuffer().append((char[])null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void appendArrayRange() {
        char[] a = { 'x', 'y', 'z' };
        StringBuffer sb = new StringBuffer("ab");
        sb.append(a, 1, 2);
        //@ check sb.length() == 4 && sb.charAt(2) == 'y' && sb.charAt(3) == 'z';
    }

    public static void appendArrayBadRange() {
        boolean threw = false;
        try { new StringBuffer().append(new char[3], 2, 2); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void appendNullArrayRange() {
        boolean threw = false;
        try { new StringBuffer().append((char[])null, 0, 0); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void appendChar() {
        StringBuffer sb = new StringBuffer("ab");
        sb.append('c');
        //@ check sb.length() == 3 && sb.charAt(2) == 'c';
    }

    public static void appendPrimitives() {
        StringBuffer sb = new StringBuffer();
        StringBuffer r = sb.append(true).append(1).append(2L).append(1.0f).append(2.0);
        //@ check r == sb;
    }

    public static void appendCodePoint() {
        StringBuffer sb = new StringBuffer();
        sb.appendCodePoint('a');
        sb.appendCodePoint(0x1F600);
        //@ check sb.length() == 3 && sb.charAt(0) == 'a';
        //@ check sb.charAt(1) == 0xD83D && sb.charAt(2) == 0xDE00;
    }

    public static void appendBadCodePoint() {
        boolean threw = false;
        try { new StringBuffer().appendCodePoint(0x110000); } catch (IllegalArgumentException e) { threw = true; }
        //@ check threw;
    }

    public static void ensureCapacity() {
        StringBuffer sb = new StringBuffer("ab");
        sb.ensureCapacity(100);
        //@ check sb.capacity() >= 100 && sb.length() == 2 && sb.charAt(1) == 'b';
    }

    public static void reverse() {
        StringBuffer sb = new StringBuffer("ab");
        StringBuffer r = sb.reverse();
        //@ check r == sb && sb.length() == 2;
    }

    public static void reverseFirst() {
        StringBuffer sb = new StringBuffer();
        sb.append('a').append('b');
        sb.reverse();
        //@ check sb.charAt(0) == 'b';
    }

    public static void reverseLast() {
        StringBuffer sb = new StringBuffer();
        sb.append('a').append('b');
        sb.reverse();
        //@ check sb.charAt(1) == 'a';
    }

    public static void reversePairHigh() {
        StringBuffer sb = new StringBuffer(); // a surrogate pair keeps its order
        sb.append((char)0xD83D).append((char)0xDE00);
        sb.reverse();
        char c = sb.charAt(0);
        //@ check c == 0xD83D;
    }

    public static void reversePairLow() {
        StringBuffer sb = new StringBuffer();
        sb.append((char)0xD83D).append((char)0xDE00);
        sb.reverse();
        char c = sb.charAt(1);
        //@ check c == 0xDE00;
    }

    public static void reverseUnpaired() {
        StringBuffer sb = new StringBuffer(); // a low surrogate followed by a high one is not a pair
        sb.append((char)0xDE00).append((char)0xD83D);
        sb.reverse();
        //@ check sb.charAt(0) == 0xD83D;
    }

    public static void edits() {
        StringBuffer sb = new StringBuffer("abc");
        sb.setCharAt(1, 'x');
        //@ check sb.length() == 3 && sb.charAt(1) == 'x' && sb.charAt(2) == 'c';
        sb.deleteCharAt(0);
        //@ check sb.length() == 2 && sb.charAt(0) == 'x';
    }

    public static void tostring() {
        StringBuffer sb = new StringBuffer("ab");
        String s = sb.toString();
        //@ check s.length() == 2 && s.charAt(1) == 'b';
    }

    public static void wrong_append() {
        StringBuffer sb = new StringBuffer("ab");
        sb.append("cd");
        //@ check sb.length() == 2;
    }

    public static void wrong_appendNullString() {
        StringBuffer sb = new StringBuffer("ab");
        sb.append((String)null);
        //@ check sb.length() == 2;
    }

    public static void wrong_appendSelf() {
        StringBuffer sb = new StringBuffer("ab");
        sb.append(sb);
        //@ check sb.length() == 5;
    }

    public static void wrong_appendSequenceRange() {
        StringBuffer sb = new StringBuffer("ab");
        sb.append("wxyz", 1, 3);
        //@ check sb.length() == 6;
    }

    public static void wrong_appendArray() {
        StringBuffer sb = new StringBuffer("ab");
        sb.append(new char[3]);
        //@ check sb.length() == 4;
    }

    public static void wrong_appendArrayRange() {
        StringBuffer sb = new StringBuffer("ab");
        sb.append(new char[3], 1, 2);
        //@ check sb.length() == 5;
    }

    public static void wrong_appendCodePoint() {
        StringBuffer sb = new StringBuffer("ab");
        sb.appendCodePoint(0x1F600);
        //@ check sb.length() == 3;
    }

    public static void wrong_reverse() {
        StringBuffer sb = new StringBuffer("ab");
        sb.reverse();
        //@ check sb.charAt(0) == 'a';
    }

    public static void wrong_ensureCapacity() {
        StringBuffer sb = new StringBuffer("ab");
        sb.ensureCapacity(100);
        //@ check sb.capacity() == 18;
    }

    public static void wrong_appendCapacity() {
        StringBuffer sb = new StringBuffer("ab");
        sb.append("0123456789012345678901234567890123456789");
        //@ check sb.capacity() == 18;
    }

    public static void wrong_appendSequenceBadRange() {
        StringBuffer sb = new StringBuffer("ab");
        boolean threw = false;
        try { sb.append("abc", 2, 9); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_appendNullArray() {
        StringBuffer sb = new StringBuffer("ab");
        boolean threw = false;
        try { sb.append((char[])null); } catch (NullPointerException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_appendArrayBadRange() {
        StringBuffer sb = new StringBuffer("ab");
        boolean threw = false;
        try { sb.append(new char[3], 2, 2); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_appendBadCodePoint() {
        StringBuffer sb = new StringBuffer("ab");
        boolean threw = false;
        try { sb.appendCodePoint(0x110000); } catch (IllegalArgumentException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_negativeSize() {
        boolean threw = false;
        try { new StringBuffer(-1); } catch (NegativeArraySizeException e) { threw = true; }
        //@ check !threw;
    }
}
