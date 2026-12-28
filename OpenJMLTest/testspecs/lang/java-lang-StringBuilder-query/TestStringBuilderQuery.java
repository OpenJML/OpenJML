// Client test of the specifications of java.lang.StringBuilder: constructors and methods that do not change the builder
public class TestStringBuilderQuery {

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
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.charAt(3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void substringFrom() {
        StringBuilder sb = new StringBuilder("abc");
        String s = sb.substring(1);
        //@ check s.length() == 2 && s.charAt(0) == 'b';
    }

    public static void substring() {
        StringBuilder sb = new StringBuilder("abc");
        String s = sb.substring(1, 2);
        //@ check s.length() == 1 && s.charAt(0) == 'b';
    }

    public static void substringBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.substring(4); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void substringBadRange() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.substring(2, 1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void subSequence() {
        StringBuilder sb = new StringBuilder("abc");
        CharSequence s = sb.subSequence(1, 3);
        //@ check s.length() == 2 && s.charAt(1) == 'c';
    }

    public static void subSequenceBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.subSequence(1, 4); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void isEmpty() {
        StringBuilder sb = new StringBuilder("abc");
        boolean b = sb.isEmpty();
        //@ check !b;
    }

    public static void getChars() {
        StringBuilder sb = new StringBuilder("abc");
        char[] d = { 'x', 'y', 'z' };
        sb.getChars(1, 3, d, 0);
        //@ check d[0] == 'b' && d[1] == 'c' && d[2] == 'z';
    }

    public static void getCharsBadSource() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.getChars(1, 4, new char[9], 0); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void getCharsBadDestination() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.getChars(0, 3, new char[2], 0); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void getCharsNull() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.getChars(0, 1, null, 0); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void indexOf() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.indexOf("b");
        //@ check k == 1;
    }

    public static void indexOfAbsent() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.indexOf("x");
        //@ check k == -1;
    }

    public static void indexOfNull() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.indexOf(null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void indexOfFrom() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.indexOf("b", 2);
        //@ check k == -1;
    }

    public static void indexOfEmptyFrom() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.indexOf("", 10);
        //@ check k == 3;
    }

    public static void lastIndexOf() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.lastIndexOf("a");
        //@ check k == 0;
    }

    public static void lastIndexOfNull() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.lastIndexOf(null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void lastIndexOfFrom() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.lastIndexOf("c", 1);
        //@ check k == -1;
    }

    public static void lastIndexOfNegative() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.lastIndexOf("a", -1);
        //@ check k == -1;
    }

    public static void compareEqual() {
        StringBuilder a = new StringBuilder("a");
        StringBuilder b = new StringBuilder("b");
        int k = a.compareTo(new StringBuilder("a"));
        //@ check k == 0;
    }

    public static void compareLess() {
        StringBuilder a = new StringBuilder("a");
        StringBuilder b = new StringBuilder("b");
        int k = a.compareTo(b);
        //@ check k < 0;
    }

    public static void compareNull() {
        StringBuilder a = new StringBuilder("a");
        StringBuilder b = new StringBuilder("b");
        boolean threw = false;
        try { a.compareTo(null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void codePointAt() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.codePointAt(1);
        //@ check k == 'b';
    }

    public static void codePointAtPair() {
        StringBuilder sb = new StringBuilder();
        sb.append((char)0xD83D).append((char)0xDE00);
        int k = sb.codePointAt(0);
        //@ check k == 0x1F600;
    }

    public static void codePointAtBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.codePointAt(3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void codePointBefore() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.codePointBefore(1);
        //@ check k == 'a';
    }

    public static void codePointBeforePair() {
        StringBuilder sb = new StringBuilder();
        sb.append((char)0xD83D).append((char)0xDE00);
        int k = sb.codePointBefore(2);
        //@ check k == 0x1F600;
    }

    public static void codePointBeforeBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.codePointBefore(0); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void codePointCount() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.codePointCount(0, 3);
        //@ check 2 <= k <= 3;
    }

    public static void codePointCountBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.codePointCount(2, 1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void offsetByCodePoints() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.offsetByCodePoints(2, 0);
        //@ check k == 2;
    }

    public static void offsetByCodePointsBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.offsetByCodePoints(1, 3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void streams() {
        StringBuilder sb = new StringBuilder("abc");
        var s = sb.chars();
        var t = sb.codePoints();
        //@ check s != null && t != null && sb.length() == 3;
    }

    public static void sequenceConstructor() {
        StringBuilder sb = new StringBuilder((CharSequence)"abc");
        //@ check sb.length() == 3 && sb.charAt(1) == 'b';
    }

    public static void nullStringConstructor() {
        boolean threw = false;
        try { new StringBuilder((String)null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void nullSequenceConstructor() {
        boolean threw = false;
        try { new StringBuilder((CharSequence)null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void wrong_charAtBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.charAt(3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_substring() {
        StringBuilder sb = new StringBuilder("abc");
        String s = sb.substring(1, 2);
        //@ check s.length() == 2;
    }

    public static void wrong_substringBadRange() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.substring(2, 1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_subSequence() {
        StringBuilder sb = new StringBuilder("abc");
        CharSequence s = sb.subSequence(1, 3);
        //@ check s.length() == 3;
    }

    public static void wrong_isEmpty() {
        StringBuilder sb = new StringBuilder("abc");
        boolean b = sb.isEmpty();
        //@ check b;
    }

    public static void wrong_getChars() {
        StringBuilder sb = new StringBuilder("abc");
        char[] d = { 'x', 'y', 'z' };
        sb.getChars(1, 3, d, 0);
        //@ check d[0] == 'x';
    }

    public static void wrong_getCharsNull() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.getChars(0, 1, null, 0); } catch (NullPointerException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_indexOf() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.indexOf("b");
        //@ check k == 2;
    }

    public static void wrong_indexOfNull() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.indexOf(null); } catch (NullPointerException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_indexOfFrom() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.indexOf("b", 2);
        //@ check k == 1;
    }

    public static void wrong_lastIndexOf() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.lastIndexOf("a");
        //@ check k == -1;
    }

    public static void wrong_lastIndexOfFrom() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.lastIndexOf("c", 1);
        //@ check k == 2;
    }

    public static void wrong_compare() {
        StringBuilder a = new StringBuilder("a");
        StringBuilder b = new StringBuilder("b");
        int k = a.compareTo(b);
        //@ check k == 0;
    }

    public static void wrong_compareNull() {
        StringBuilder a = new StringBuilder("a");
        StringBuilder b = new StringBuilder("b");
        boolean threw = false;
        try { a.compareTo(null); } catch (NullPointerException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_codePointAtPair() {
        StringBuilder sb = new StringBuilder();
        sb.append((char)0xD83D).append((char)0xDE00);
        int k = sb.codePointAt(0);
        //@ check k == 0xD83D;
    }

    public static void wrong_codePointBefore() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.codePointBefore(1);
        //@ check k == 'b';
    }

    public static void wrong_codePointCount() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.codePointCount(0, 3);
        //@ check k == 4;
    }

    public static void wrong_offsetByCodePoints() {
        StringBuilder sb = new StringBuilder("abc");
        int k = sb.offsetByCodePoints(2, 0);
        //@ check k == 3;
    }

    public static void wrong_constructor() {
        StringBuilder sb = new StringBuilder("abc");
        //@ check sb.length() == 0;
    }

    public static void wrong_nullStringConstructor() {
        boolean threw = false;
        try { new StringBuilder((String)null); } catch (NullPointerException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_tostring() {
        StringBuilder sb = new StringBuilder("abc");
        String s = sb.toString();
        //@ check s.length() == 2;
    }
}
