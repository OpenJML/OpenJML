// Client test of the specifications of java.lang.StringBuffer: constructors and methods that do not change the builder
public class TestStringBufferQuery {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        charAtBad();
        substringFrom();
        substring();
        substringBad();
        substringBadRange();
        subSequence();
        subSequenceBad();
        isEmpty();
        getChars();
        getCharsBadSource();
        getCharsBadDestination();
        getCharsNull();
        indexOf();
        indexOfAbsent();
        indexOfNull();
        indexOfFrom();
        indexOfEmptyFrom();
        lastIndexOf();
        lastIndexOfNull();
        lastIndexOfFrom();
        lastIndexOfNegative();
        compareEqual();
        compareLess();
        compareNull();
        codePointAt();
        codePointAtPair();
        codePointAtBad();
        codePointBefore();
        codePointBeforePair();
        codePointBeforeBad();
        codePointCount();
        codePointCountBad();
        offsetByCodePoints();
        offsetByCodePointsBad();
        streams();
        sequenceConstructor();
        nullStringConstructor();
        nullSequenceConstructor();
        wrong_charAtBad();
        wrong_substring();
        wrong_substringBadRange();
        wrong_subSequence();
        wrong_isEmpty();
        wrong_getChars();
        wrong_getCharsNull();
        wrong_indexOf();
        wrong_indexOfNull();
        wrong_indexOfFrom();
        wrong_lastIndexOf();
        wrong_lastIndexOfFrom();
        wrong_compare();
        wrong_compareNull();
        wrong_codePointAtPair();
        wrong_codePointBefore();
        wrong_codePointCount();
        wrong_offsetByCodePoints();
        wrong_constructor();
        wrong_nullStringConstructor();
        wrong_tostring();
        System.out.println("DONE");
    }

    public static void charAtBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.charAt(3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void substringFrom() {
        StringBuffer sb = new StringBuffer("abc");
        String s = sb.substring(1);
        //@ check s.length() == 2 && s.charAt(0) == 'b';
    }

    public static void substring() {
        StringBuffer sb = new StringBuffer("abc");
        String s = sb.substring(1, 2);
        //@ check s.length() == 1 && s.charAt(0) == 'b';
    }

    public static void substringBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.substring(4); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void substringBadRange() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.substring(2, 1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void subSequence() {
        StringBuffer sb = new StringBuffer("abc");
        CharSequence s = sb.subSequence(1, 3);
        //@ check s.length() == 2 && s.charAt(1) == 'c';
    }

    public static void subSequenceBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.subSequence(1, 4); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void isEmpty() {
        StringBuffer sb = new StringBuffer("abc");
        boolean b = sb.isEmpty();
        //@ check !b;
    }

    public static void getChars() {
        StringBuffer sb = new StringBuffer("abc");
        char[] d = { 'x', 'y', 'z' };
        sb.getChars(1, 3, d, 0);
        //@ check d[0] == 'b' && d[1] == 'c' && d[2] == 'z';
    }

    public static void getCharsBadSource() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.getChars(1, 4, new char[9], 0); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void getCharsBadDestination() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.getChars(0, 3, new char[2], 0); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void getCharsNull() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.getChars(0, 1, null, 0); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void indexOf() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.indexOf("b");
        //@ check k == 1;
    }

    public static void indexOfAbsent() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.indexOf("x");
        //@ check k == -1;
    }

    public static void indexOfNull() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.indexOf(null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void indexOfFrom() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.indexOf("b", 2);
        //@ check k == -1;
    }

    public static void indexOfEmptyFrom() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.indexOf("", 10);
        //@ check k == 3;
    }

    public static void lastIndexOf() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.lastIndexOf("a");
        //@ check k == 0;
    }

    public static void lastIndexOfNull() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.lastIndexOf(null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void lastIndexOfFrom() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.lastIndexOf("c", 1);
        //@ check k == -1;
    }

    public static void lastIndexOfNegative() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.lastIndexOf("a", -1);
        //@ check k == -1;
    }

    public static void compareEqual() {
        StringBuffer a = new StringBuffer("a");
        StringBuffer b = new StringBuffer("b");
        int k = a.compareTo(new StringBuffer("a"));
        //@ check k == 0;
    }

    public static void compareLess() {
        StringBuffer a = new StringBuffer("a");
        StringBuffer b = new StringBuffer("b");
        int k = a.compareTo(b);
        //@ check k < 0;
    }

    public static void compareNull() {
        StringBuffer a = new StringBuffer("a");
        StringBuffer b = new StringBuffer("b");
        boolean threw = false;
        try { a.compareTo(null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void codePointAt() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.codePointAt(1);
        //@ check k == 'b';
    }

    public static void codePointAtPair() {
        StringBuffer sb = new StringBuffer();
        sb.append((char)0xD83D).append((char)0xDE00);
        int k = sb.codePointAt(0);
        //@ check k == 0x1F600;
    }

    public static void codePointAtBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.codePointAt(3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void codePointBefore() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.codePointBefore(1);
        //@ check k == 'a';
    }

    public static void codePointBeforePair() {
        StringBuffer sb = new StringBuffer();
        sb.append((char)0xD83D).append((char)0xDE00);
        int k = sb.codePointBefore(2);
        //@ check k == 0x1F600;
    }

    public static void codePointBeforeBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.codePointBefore(0); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void codePointCount() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.codePointCount(0, 3);
        //@ check 2 <= k <= 3;
    }

    public static void codePointCountBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.codePointCount(2, 1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void offsetByCodePoints() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.offsetByCodePoints(2, 0);
        //@ check k == 2;
    }

    public static void offsetByCodePointsBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.offsetByCodePoints(1, 3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void streams() {
        StringBuffer sb = new StringBuffer("abc");
        var s = sb.chars();
        var t = sb.codePoints();
        //@ check s != null && t != null && sb.length() == 3;
    }

    public static void sequenceConstructor() {
        StringBuffer sb = new StringBuffer((CharSequence)"abc");
        //@ check sb.length() == 3 && sb.charAt(1) == 'b';
    }

    public static void nullStringConstructor() {
        boolean threw = false;
        try { new StringBuffer((String)null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void nullSequenceConstructor() {
        boolean threw = false;
        try { new StringBuffer((CharSequence)null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void wrong_charAtBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.charAt(3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_substring() {
        StringBuffer sb = new StringBuffer("abc");
        String s = sb.substring(1, 2);
        //@ check s.length() == 2;
    }

    public static void wrong_substringBadRange() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.substring(2, 1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_subSequence() {
        StringBuffer sb = new StringBuffer("abc");
        CharSequence s = sb.subSequence(1, 3);
        //@ check s.length() == 3;
    }

    public static void wrong_isEmpty() {
        StringBuffer sb = new StringBuffer("abc");
        boolean b = sb.isEmpty();
        //@ check b;
    }

    public static void wrong_getChars() {
        StringBuffer sb = new StringBuffer("abc");
        char[] d = { 'x', 'y', 'z' };
        sb.getChars(1, 3, d, 0);
        //@ check d[0] == 'x';
    }

    public static void wrong_getCharsNull() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.getChars(0, 1, null, 0); } catch (NullPointerException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_indexOf() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.indexOf("b");
        //@ check k == 2;
    }

    public static void wrong_indexOfNull() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.indexOf(null); } catch (NullPointerException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_indexOfFrom() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.indexOf("b", 2);
        //@ check k == 1;
    }

    public static void wrong_lastIndexOf() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.lastIndexOf("a");
        //@ check k == -1;
    }

    public static void wrong_lastIndexOfFrom() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.lastIndexOf("c", 1);
        //@ check k == 2;
    }

    public static void wrong_compare() {
        StringBuffer a = new StringBuffer("a");
        StringBuffer b = new StringBuffer("b");
        int k = a.compareTo(b);
        //@ check k == 0;
    }

    public static void wrong_compareNull() {
        StringBuffer a = new StringBuffer("a");
        StringBuffer b = new StringBuffer("b");
        boolean threw = false;
        try { a.compareTo(null); } catch (NullPointerException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_codePointAtPair() {
        StringBuffer sb = new StringBuffer();
        sb.append((char)0xD83D).append((char)0xDE00);
        int k = sb.codePointAt(0);
        //@ check k == 0xD83D;
    }

    public static void wrong_codePointBefore() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.codePointBefore(1);
        //@ check k == 'b';
    }

    public static void wrong_codePointCount() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.codePointCount(0, 3);
        //@ check k == 4;
    }

    public static void wrong_offsetByCodePoints() {
        StringBuffer sb = new StringBuffer("abc");
        int k = sb.offsetByCodePoints(2, 0);
        //@ check k == 3;
    }

    public static void wrong_constructor() {
        StringBuffer sb = new StringBuffer("abc");
        //@ check sb.length() == 0;
    }

    public static void wrong_nullStringConstructor() {
        boolean threw = false;
        try { new StringBuffer((String)null); } catch (NullPointerException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_tostring() {
        StringBuffer sb = new StringBuffer("abc");
        String s = sb.toString();
        //@ check s.length() == 2;
    }
}
