// Client test of the specifications of java.lang.StringBuilder: methods other than append and reverse that change the builder
public class TestStringBuilderEdit {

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
        StringBuilder sb = new StringBuilder("abc");
        sb.setLength(2);
        //@ check sb.length() == 2 && sb.charAt(1) == 'b';
    }

    public static void setLengthLonger() {
        StringBuilder sb = new StringBuilder("abc");
        sb.setLength(5);
        //@ check sb.length() == 5 && sb.charAt(2) == 'c' && sb.charAt(4) == 0;
    }

    public static void setLengthNegative() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.setLength(-1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void trimToSize() {
        StringBuilder sb = new StringBuilder("abc");
        sb.trimToSize();
        //@ check sb.length() == 3 && sb.charAt(2) == 'c' && sb.capacity() >= 3;
    }

    public static void delete() {
        StringBuilder sb = new StringBuilder("abc");
        StringBuilder r = sb.delete(0, 2);
        //@ check r == sb && sb.length() == 1 && sb.charAt(0) == 'c';
    }

    public static void deleteToEnd() {
        StringBuilder sb = new StringBuilder("abc");
        sb.delete(1, 99);
        //@ check sb.length() == 1 && sb.charAt(0) == 'a';
    }

    public static void deleteBadStart() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.delete(4, 9); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void deleteBadRange() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.delete(2, 1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void deleteCharAt() {
        StringBuilder sb = new StringBuilder("abc");
        sb.deleteCharAt(0);
        //@ check sb.length() == 2 && sb.charAt(0) == 'b';
    }

    public static void deleteCharAtBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.deleteCharAt(3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void replace() {
        StringBuilder sb = new StringBuilder("abc");
        sb.replace(1, 2, "xy");
        //@ check sb.length() == 4 && sb.charAt(2) == 'y' && sb.charAt(3) == 'c';
    }

    public static void replaceToEnd() {
        StringBuilder sb = new StringBuilder("abc");
        sb.replace(1, 99, "x");
        //@ check sb.length() == 2 && sb.charAt(1) == 'x';
    }

    public static void replaceBadRange() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.replace(2, 1, "x"); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void replaceNull() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.replace(0, 1, null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void setCharAt() {
        StringBuilder sb = new StringBuilder("abc");
        sb.setCharAt(1, 'x');
        //@ check sb.length() == 3 && sb.charAt(0) == 'a' && sb.charAt(1) == 'x';
    }

    public static void setCharAtBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.setCharAt(3, 'x'); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertChar() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, 'x');
        //@ check sb.length() == 4 && sb.charAt(1) == 'x' && sb.charAt(2) == 'b';
    }

    public static void insertCharBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.insert(4, 'x'); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertString() {
        StringBuilder sb = new StringBuilder("abc");
        StringBuilder r = sb.insert(1, "xy");
        //@ check r == sb && sb.length() == 5 && sb.charAt(2) == 'y' && sb.charAt(3) == 'b';
    }

    public static void insertNullString() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, (String)null);
        //@ check sb.length() == 7 && sb.charAt(1) == 'n';
    }

    public static void insertStringBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.insert(-1, "x"); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertArray() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, new char[] { 'x', 'y' });
        //@ check sb.length() == 5 && sb.charAt(2) == 'y';
    }

    public static void insertArrayRest() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, new char[] { 'x', 'y' });
        //@ check sb.charAt(3) == 'b';
    }

    public static void insertNullArray() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.insert(1, (char[])null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void insertArrayBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.insert(4, new char[1]); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertArrayRangeLength() {
        StringBuilder sb = new StringBuilder("abc");
        char[] d = { 'x', 'y', 'z' };
        sb.insert(1, d, 1, 2);
        //@ check sb.length() == 5;
    }

    public static void insertArrayRange() {
        StringBuilder sb = new StringBuilder("abc");
        char[] d = { 'x', 'y', 'z' };
        sb.insert(1, d, 1, 2);
        //@ check sb.charAt(1) == 'y';
    }

    public static void insertArrayRangeRest() {
        StringBuilder sb = new StringBuilder("abc");
        char[] d = { 'x', 'y', 'z' };
        sb.insert(1, d, 1, 2);
        //@ check sb.charAt(3) == 'b';
    }

    public static void insertArrayBadRange() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.insert(1, new char[2], 1, 2); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertSequence() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, (CharSequence)"xy");
        //@ check sb.length() == 5 && sb.charAt(1) == 'x';
    }

    public static void insertNullSequence() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(0, (CharSequence)null);
        //@ check sb.length() == 7 && sb.charAt(3) == 'l';
    }

    public static void insertSelf() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, sb);
        //@ check sb.length() == 6;
    }

    public static void insertSequenceRange() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, "wxyz", 1, 3);
        //@ check sb.length() == 5 && sb.charAt(1) == 'x' && sb.charAt(3) == 'b';
    }

    public static void insertSequenceBadRange() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.insert(1, "xy", 1, 3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertNullObject() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, (Object)null);
        //@ check sb.length() == 7;
    }

    public static void insertObject() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, (Object)new int[0]);
        //@ check sb.length() >= 3 && sb.charAt(0) == 'a';
    }

    public static void insertObjectBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.insert(4, (Object)null); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertBoolean() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, true);
        //@ check sb.length() == 7 && sb.charAt(1) == 't' && sb.charAt(5) == 'b';
    }

    public static void insertInt() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, 5);
        //@ check sb.length() >= 4 && sb.charAt(0) == 'a';
    }

    public static void insertIntBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.insert(4, 5); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertLong() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, 5L);
        //@ check sb.length() >= 4 && sb.charAt(0) == 'a';
    }

    public static void insertLongBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.insert(4, 5L); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertFloat() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, 5.0f);
        //@ check sb.length() >= 4 && sb.charAt(0) == 'a';
    }

    public static void insertFloatBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.insert(4, 5.0f); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void insertDouble() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, 5.0);
        //@ check sb.length() >= 4 && sb.charAt(0) == 'a';
    }

    public static void insertDoubleBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.insert(4, 5.0); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check threw;
    }

    public static void appendBoolean() {
        StringBuilder sb = new StringBuilder("abc");
        sb.append(false);
        //@ check sb.length() == 8 && sb.charAt(3) == 'f';
    }

    public static void appendInt() {
        StringBuilder sb = new StringBuilder("abc");
        sb.append(5);
        //@ check 4 <= sb.length() <= 14 && sb.charAt(2) == 'c';
    }

    public static void appendLong() {
        StringBuilder sb = new StringBuilder("abc");
        sb.append(5L);
        //@ check 4 <= sb.length() <= 23 && sb.charAt(2) == 'c';
    }

    public static void appendFloat() {
        StringBuilder sb = new StringBuilder("abc");
        sb.append(5.0f);
        //@ check sb.length() >= 6 && sb.charAt(2) == 'c';
    }

    public static void appendDouble() {
        StringBuilder sb = new StringBuilder("abc");
        sb.append(5.0);
        //@ check sb.length() >= 6 && sb.charAt(2) == 'c';
    }

    public static void appendStringObject() {
        StringBuilder sb = new StringBuilder("abc");
        Object o = "xy";
        sb.append(o);
        //@ check sb.length() == 5 && sb.charAt(4) == 'y';
    }

    public static void appendObject() {
        StringBuilder sb = new StringBuilder("abc");
        sb.append(new Object());
        //@ check sb.length() >= 3 && sb.charAt(2) == 'c';
    }

    public static void repeatCodePoint() {
        StringBuilder sb = new StringBuilder("abc");
        sb.repeat('x', 3);
        //@ check sb.length() == 6 && sb.charAt(2) == 'c' && sb.charAt(5) == 'x';
    }

    public static void repeatPair() {
        StringBuilder sb = new StringBuilder("abc");
        sb.repeat(0x1F600, 2);
        //@ check sb.length() == 7 && sb.charAt(4) == 0xDE00;
    }

    public static void repeatBadZeroTimes() {
        StringBuilder sb = new StringBuilder("abc");
        sb.repeat(0x110000, 0);
        //@ check sb.length() == 3;
    }

    public static void repeatBadCodePoint() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.repeat(0x110000, 1); } catch (IllegalArgumentException e) { threw = true; }
        //@ check threw;
    }

    public static void repeatNegative() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.repeat('x', -1); } catch (IllegalArgumentException e) { threw = true; }
        //@ check threw;
    }

    public static void repeatSequence() {
        StringBuilder sb = new StringBuilder("abc");
        sb.repeat("xy", 2);
        //@ check sb.length() == 7 && sb.charAt(5) == 'x' && sb.charAt(6) == 'y';
    }

    public static void repeatSequenceThrice() {
        StringBuilder sb = new StringBuilder("abc");
        sb.repeat("xy", 3);
        //@ check sb.length() >= 5 && sb.charAt(4) == 'y';
    }

    public static void repeatNull() {
        StringBuilder sb = new StringBuilder("abc");
        sb.repeat((CharSequence)null, 2);
        //@ check sb.length() == 11;
    }

    public static void repeatSequenceNegative() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.repeat("xy", -1); } catch (IllegalArgumentException e) { threw = true; }
        //@ check threw;
    }

    public static void wrong_setLength() {
        StringBuilder sb = new StringBuilder("abc");
        sb.setLength(2);
        //@ check sb.length() == 3;
    }

    public static void wrong_setLengthNegative() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.setLength(-1); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_trimToSize() {
        StringBuilder sb = new StringBuilder("abc");
        sb.trimToSize();
        //@ check sb.capacity() < 3;
    }

    public static void wrong_delete() {
        StringBuilder sb = new StringBuilder("abc");
        sb.delete(0, 2);
        //@ check sb.length() == 3;
    }

    public static void wrong_deleteBadStart() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.delete(4, 9); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_deleteCharAt() {
        StringBuilder sb = new StringBuilder("abc");
        sb.deleteCharAt(0);
        //@ check sb.length() == 3;
    }

    public static void wrong_deleteCharAtBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.deleteCharAt(3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_replace() {
        StringBuilder sb = new StringBuilder("abc");
        sb.replace(1, 2, "xy");
        //@ check sb.length() == 3;
    }

    public static void wrong_replaceNull() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.replace(0, 1, null); } catch (NullPointerException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_setCharAt() {
        StringBuilder sb = new StringBuilder("abc");
        sb.setCharAt(1, 'x');
        //@ check sb.charAt(1) == 'b';
    }

    public static void wrong_setCharAtBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.setCharAt(3, 'x'); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_insertChar() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, 'x');
        //@ check sb.charAt(1) == 'b';
    }

    public static void wrong_insertString() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, "xy");
        //@ check sb.length() == 3;
    }

    public static void wrong_insertStringBad() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.insert(-1, "x"); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_insertArray() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, new char[2]);
        //@ check sb.length() == 4;
    }

    public static void wrong_insertArrayRange() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, new char[3], 1, 2);
        //@ check sb.length() == 6;
    }

    public static void wrong_insertArrayBadRange() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.insert(1, new char[2], 1, 2); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_insertSequence() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, (CharSequence)"xy");
        //@ check sb.length() == 4;
    }

    public static void wrong_insertSelfContents() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, sb);
        //@ check sb.charAt(2) == 'b';
    }

    public static void wrong_insertSequenceRange() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, "wxyz", 1, 3);
        //@ check sb.length() == 7;
    }

    public static void wrong_insertSequenceBadRange() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.insert(1, "xy", 1, 3); } catch (IndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_insertBoolean() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, true);
        //@ check sb.length() == 8;
    }

    public static void wrong_insertInt() {
        StringBuilder sb = new StringBuilder("abc");
        sb.insert(1, 5);
        //@ check sb.length() == 3;
    }

    public static void wrong_appendBoolean() {
        StringBuilder sb = new StringBuilder("abc");
        sb.append(false);
        //@ check sb.length() == 7;
    }

    public static void wrong_appendInt() {
        StringBuilder sb = new StringBuilder("abc");
        sb.append(5);
        //@ check sb.length() == 3;
    }

    public static void wrong_repeatCodePoint() {
        StringBuilder sb = new StringBuilder("abc");
        sb.repeat('x', 3);
        //@ check sb.length() == 4;
    }

    public static void wrong_repeatNegative() {
        StringBuilder sb = new StringBuilder("abc");
        boolean threw = false;
        try { sb.repeat('x', -1); } catch (IllegalArgumentException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_repeatSequence() {
        StringBuilder sb = new StringBuilder("abc");
        sb.repeat("xy", 2);
        //@ check sb.length() == 5;
    }
}
