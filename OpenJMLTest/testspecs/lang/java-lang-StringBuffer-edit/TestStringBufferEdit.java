// Client test of the specifications of java.lang.StringBuffer: methods other than append and reverse that change the builder
public class TestStringBufferEdit {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        setLengthShorter();
        setLengthLonger();
        setLengthNegative();
        trimToSize();
        delete();
        deleteToEnd();
        deleteBadStart();
        deleteBadRange();
        deleteCharAt();
        deleteCharAtBad();
        replace();
        replaceToEnd();
        replaceBadRange();
        replaceNull();
        setCharAt();
        setCharAtBad();
        insertChar();
        insertCharBad();
        insertString();
        insertNullString();
        insertStringBad();
        insertArray();
        insertArrayRest();
        insertNullArray();
        insertArrayBad();
        insertArrayRangeLength();
        insertArrayRange();
        insertArrayRangeRest();
        insertArrayBadRange();
        insertSequence();
        insertNullSequence();
        insertSelf();
        insertSequenceRange();
        insertSequenceBadRange();
        insertNullObject();
        insertObject();
        insertObjectBad();
        insertBoolean();
        insertInt();
        insertIntBad();
        insertLong();
        insertLongBad();
        insertFloat();
        insertFloatBad();
        insertDouble();
        insertDoubleBad();
        appendBoolean();
        appendInt();
        appendLong();
        appendFloat();
        appendDouble();
        appendStringObject();
        appendObject();
        repeatCodePoint();
        repeatPair();
        repeatBadZeroTimes();
        repeatBadCodePoint();
        repeatNegative();
        repeatSequence();
        repeatSequenceThrice();
        repeatNull();
        repeatSequenceNegative();
        wrong_setLength();
        wrong_setLengthNegative();
        wrong_trimToSize();
        wrong_delete();
        wrong_deleteBadStart();
        wrong_deleteCharAt();
        wrong_deleteCharAtBad();
        wrong_replace();
        wrong_replaceNull();
        wrong_setCharAt();
        wrong_setCharAtBad();
        wrong_insertChar();
        wrong_insertString();
        wrong_insertStringBad();
        wrong_insertArray();
        wrong_insertArrayRange();
        wrong_insertArrayBadRange();
        wrong_insertSequence();
        wrong_insertSelfContents();
        wrong_insertSequenceRange();
        wrong_insertSequenceBadRange();
        wrong_insertBoolean();
        wrong_insertInt();
        wrong_appendBoolean();
        wrong_appendInt();
        wrong_repeatCodePoint();
        wrong_repeatNegative();
        wrong_repeatSequence();
        System.out.println("DONE");
    }

    public static void setLengthShorter() {
        StringBuffer sb = new StringBuffer("abc");
        sb.setLength(2);
        //@ check sb.length() == 2 && sb.charAt(1) == 'b';
    }

    public static void setLengthLonger() {
        StringBuffer sb = new StringBuffer("abc");
        sb.setLength(5);
        //@ check sb.length() == 5 && sb.charAt(2) == 'c' && sb.charAt(4) == 0;
    }

    public static void setLengthNegative() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.setLength(-1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void trimToSize() {
        StringBuffer sb = new StringBuffer("abc");
        sb.trimToSize();
        //@ check sb.length() == 3 && sb.charAt(2) == 'c' && sb.capacity() >= 3;
    }

    public static void delete() {
        StringBuffer sb = new StringBuffer("abc");
        StringBuffer r = sb.delete(0, 2);
        //@ check r == sb && sb.length() == 1 && sb.charAt(0) == 'c';
    }

    public static void deleteToEnd() {
        StringBuffer sb = new StringBuffer("abc");
        sb.delete(1, 99);
        //@ check sb.length() == 1 && sb.charAt(0) == 'a';
    }

    public static void deleteBadStart() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.delete(4, 9); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void deleteBadRange() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.delete(2, 1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void deleteCharAt() {
        StringBuffer sb = new StringBuffer("abc");
        sb.deleteCharAt(0);
        //@ check sb.length() == 2 && sb.charAt(0) == 'b';
    }

    public static void deleteCharAtBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.deleteCharAt(3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void replace() {
        StringBuffer sb = new StringBuffer("abc");
        sb.replace(1, 2, "xy");
        //@ check sb.length() == 4 && sb.charAt(2) == 'y' && sb.charAt(3) == 'c';
    }

    public static void replaceToEnd() {
        StringBuffer sb = new StringBuffer("abc");
        sb.replace(1, 99, "x");
        //@ check sb.length() == 2 && sb.charAt(1) == 'x';
    }

    public static void replaceBadRange() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.replace(2, 1, "x"); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void replaceNull() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.replace(0, 1, null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void setCharAt() {
        StringBuffer sb = new StringBuffer("abc");
        sb.setCharAt(1, 'x');
        //@ check sb.length() == 3 && sb.charAt(0) == 'a' && sb.charAt(1) == 'x';
    }

    public static void setCharAtBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.setCharAt(3, 'x'); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertChar() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, 'x');
        //@ check sb.length() == 4 && sb.charAt(1) == 'x' && sb.charAt(2) == 'b';
    }

    public static void insertCharBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.insert(4, 'x'); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertString() {
        StringBuffer sb = new StringBuffer("abc");
        StringBuffer r = sb.insert(1, "xy");
        //@ check r == sb && sb.length() == 5 && sb.charAt(2) == 'y' && sb.charAt(3) == 'b';
    }

    public static void insertNullString() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, (String)null);
        //@ check sb.length() == 7 && sb.charAt(1) == 'n';
    }

    public static void insertStringBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.insert(-1, "x"); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertArray() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, new char[] { 'x', 'y' });
        //@ check sb.length() == 5 && sb.charAt(2) == 'y';
    }

    public static void insertArrayRest() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, new char[] { 'x', 'y' });
        //@ check sb.charAt(3) == 'b';
    }

    public static void insertNullArray() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.insert(1, (char[])null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void insertArrayBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.insert(4, new char[1]); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertArrayRangeLength() {
        StringBuffer sb = new StringBuffer("abc");
        char[] d = { 'x', 'y', 'z' };
        sb.insert(1, d, 1, 2);
        //@ check sb.length() == 5;
    }

    public static void insertArrayRange() {
        StringBuffer sb = new StringBuffer("abc");
        char[] d = { 'x', 'y', 'z' };
        sb.insert(1, d, 1, 2);
        //@ check sb.charAt(1) == 'y';
    }

    public static void insertArrayRangeRest() {
        StringBuffer sb = new StringBuffer("abc");
        char[] d = { 'x', 'y', 'z' };
        sb.insert(1, d, 1, 2);
        //@ check sb.charAt(3) == 'b';
    }

    public static void insertArrayBadRange() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.insert(1, new char[2], 1, 2); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertSequence() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, (CharSequence)"xy");
        //@ check sb.length() == 5 && sb.charAt(1) == 'x';
    }

    public static void insertNullSequence() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(0, (CharSequence)null);
        //@ check sb.length() == 7 && sb.charAt(3) == 'l';
    }

    public static void insertSelf() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, sb);
        //@ check sb.length() == 6;
    }

    public static void insertSequenceRange() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, "wxyz", 1, 3);
        //@ check sb.length() == 5 && sb.charAt(1) == 'x' && sb.charAt(3) == 'b';
    }

    public static void insertSequenceBadRange() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.insert(1, "xy", 1, 3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertNullObject() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, (Object)null);
        //@ check sb.length() == 7;
    }

    public static void insertObject() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, (Object)new int[0]);
        //@ check sb.length() >= 3 && sb.charAt(0) == 'a';
    }

    public static void insertObjectBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.insert(4, (Object)null); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertBoolean() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, true);
        //@ check sb.length() == 7 && sb.charAt(1) == 't' && sb.charAt(5) == 'b';
    }

    public static void insertInt() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, 5);
        //@ check sb.length() >= 4 && sb.charAt(0) == 'a';
    }

    public static void insertIntBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.insert(4, 5); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertLong() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, 5L);
        //@ check sb.length() >= 4 && sb.charAt(0) == 'a';
    }

    public static void insertLongBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.insert(4, 5L); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertFloat() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, 5.0f);
        //@ check sb.length() >= 4 && sb.charAt(0) == 'a';
    }

    public static void insertFloatBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.insert(4, 5.0f); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertDouble() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, 5.0);
        //@ check sb.length() >= 4 && sb.charAt(0) == 'a';
    }

    public static void insertDoubleBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.insert(4, 5.0); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void appendBoolean() {
        StringBuffer sb = new StringBuffer("abc");
        sb.append(false);
        //@ check sb.length() == 8 && sb.charAt(3) == 'f';
    }

    public static void appendInt() {
        StringBuffer sb = new StringBuffer("abc");
        sb.append(5);
        //@ check 4 <= sb.length() <= 14 && sb.charAt(2) == 'c';
    }

    public static void appendLong() {
        StringBuffer sb = new StringBuffer("abc");
        sb.append(5L);
        //@ check 4 <= sb.length() <= 23 && sb.charAt(2) == 'c';
    }

    public static void appendFloat() {
        StringBuffer sb = new StringBuffer("abc");
        sb.append(5.0f);
        //@ check sb.length() >= 6 && sb.charAt(2) == 'c';
    }

    public static void appendDouble() {
        StringBuffer sb = new StringBuffer("abc");
        sb.append(5.0);
        //@ check sb.length() >= 6 && sb.charAt(2) == 'c';
    }

    public static void appendStringObject() {
        StringBuffer sb = new StringBuffer("abc");
        Object o = "xy";
        sb.append(o);
        //@ check sb.length() == 5 && sb.charAt(4) == 'y';
    }

    public static void appendObject() {
        StringBuffer sb = new StringBuffer("abc");
        sb.append(new Object());
        //@ check sb.length() >= 3 && sb.charAt(2) == 'c';
    }

    public static void repeatCodePoint() {
        StringBuffer sb = new StringBuffer("abc");
        sb.repeat('x', 3);
        //@ check sb.length() == 6 && sb.charAt(2) == 'c' && sb.charAt(5) == 'x';
    }

    public static void repeatPair() {
        StringBuffer sb = new StringBuffer("abc");
        sb.repeat(0x1F600, 2);
        //@ check sb.length() == 7 && sb.charAt(4) == 0xDE00;
    }

    public static void repeatBadZeroTimes() {
        StringBuffer sb = new StringBuffer("abc");
        sb.repeat(0x110000, 0);
        //@ check sb.length() == 3;
    }

    public static void repeatBadCodePoint() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.repeat(0x110000, 1); } catch (IllegalArgumentException e) { threw = true; }
        //@ check threw;
    }

    public static void repeatNegative() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.repeat('x', -1); } catch (IllegalArgumentException e) { threw = true; }
        //@ check threw;
    }

    public static void repeatSequence() {
        StringBuffer sb = new StringBuffer("abc");
        sb.repeat("xy", 2);
        //@ check sb.length() == 7 && sb.charAt(5) == 'x' && sb.charAt(6) == 'y';
    }

    public static void repeatSequenceThrice() {
        StringBuffer sb = new StringBuffer("abc");
        sb.repeat("xy", 3);
        //@ check sb.length() >= 5 && sb.charAt(4) == 'y';
    }

    public static void repeatNull() {
        StringBuffer sb = new StringBuffer("abc");
        sb.repeat((CharSequence)null, 2);
        //@ check sb.length() == 11;
    }

    public static void repeatSequenceNegative() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.repeat("xy", -1); } catch (IllegalArgumentException e) { threw = true; }
        //@ check threw;
    }

    public static void wrong_setLength() {
        StringBuffer sb = new StringBuffer("abc");
        sb.setLength(2);
        //@ check sb.length() == 3;
    }

    public static void wrong_setLengthNegative() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.setLength(-1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_trimToSize() {
        StringBuffer sb = new StringBuffer("abc");
        sb.trimToSize();
        //@ check sb.capacity() < 3;
    }

    public static void wrong_delete() {
        StringBuffer sb = new StringBuffer("abc");
        sb.delete(0, 2);
        //@ check sb.length() == 3;
    }

    public static void wrong_deleteBadStart() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.delete(4, 9); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_deleteCharAt() {
        StringBuffer sb = new StringBuffer("abc");
        sb.deleteCharAt(0);
        //@ check sb.length() == 3;
    }

    public static void wrong_deleteCharAtBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.deleteCharAt(3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_replace() {
        StringBuffer sb = new StringBuffer("abc");
        sb.replace(1, 2, "xy");
        //@ check sb.length() == 3;
    }

    public static void wrong_replaceNull() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.replace(0, 1, null); } catch (NullPointerException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_setCharAt() {
        StringBuffer sb = new StringBuffer("abc");
        sb.setCharAt(1, 'x');
        //@ check sb.charAt(1) == 'b';
    }

    public static void wrong_setCharAtBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.setCharAt(3, 'x'); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_insertChar() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, 'x');
        //@ check sb.charAt(1) == 'b';
    }

    public static void wrong_insertString() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, "xy");
        //@ check sb.length() == 3;
    }

    public static void wrong_insertStringBad() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.insert(-1, "x"); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_insertArray() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, new char[2]);
        //@ check sb.length() == 4;
    }

    public static void wrong_insertArrayRange() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, new char[3], 1, 2);
        //@ check sb.length() == 6;
    }

    public static void wrong_insertArrayBadRange() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.insert(1, new char[2], 1, 2); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_insertSequence() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, (CharSequence)"xy");
        //@ check sb.length() == 4;
    }

    public static void wrong_insertSelfContents() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, sb);
        //@ check sb.charAt(2) == 'b';
    }

    public static void wrong_insertSequenceRange() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, "wxyz", 1, 3);
        //@ check sb.length() == 7;
    }

    public static void wrong_insertSequenceBadRange() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.insert(1, "xy", 1, 3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_insertBoolean() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, true);
        //@ check sb.length() == 8;
    }

    public static void wrong_insertInt() {
        StringBuffer sb = new StringBuffer("abc");
        sb.insert(1, 5);
        //@ check sb.length() == 3;
    }

    public static void wrong_appendBoolean() {
        StringBuffer sb = new StringBuffer("abc");
        sb.append(false);
        //@ check sb.length() == 7;
    }

    public static void wrong_appendInt() {
        StringBuffer sb = new StringBuffer("abc");
        sb.append(5);
        //@ check sb.length() == 3;
    }

    public static void wrong_repeatCodePoint() {
        StringBuffer sb = new StringBuffer("abc");
        sb.repeat('x', 3);
        //@ check sb.length() == 4;
    }

    public static void wrong_repeatNegative() {
        StringBuffer sb = new StringBuffer("abc");
        boolean threw = false;
        try { sb.repeat('x', -1); } catch (IllegalArgumentException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_repeatSequence() {
        StringBuffer sb = new StringBuffer("abc");
        sb.repeat("xy", 2);
        //@ check sb.length() == 5;
    }
}
