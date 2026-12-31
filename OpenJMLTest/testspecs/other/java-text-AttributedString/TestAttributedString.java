import java.text.*;
import java.text.AttributedCharacterIterator.Attribute;

public class TestAttributedString {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        iterate("abc");
        wrong_iterate_1("abc");
        wrong_iterate_2("abc");
        wrong_iterate_3("abc");
        wrong_iterate_4("abc");
        wrong_iterate_5("abc");
        add("abc");
        wrong_add_1("abc");
        wrong_add_2("abc");
        emptyText();
        wrong_emptyText();
        badRange("abc");
        wrong_badRange_1("abc");
        wrong_badRange_2("abc");
        withAttributes(java.util.Map.of(Attribute.LANGUAGE, "en"));
        wrong_withAttributes_1(java.util.Map.of(Attribute.LANGUAGE, "en"));
        wrong_withAttributes_2(java.util.Map.of(Attribute.LANGUAGE, "en"));
        copies(new AttributedString("abcd").getIterator());
        wrong_copies(new AttributedString("abcd").getIterator());
        copyRange(new AttributedString("abcd").getIterator());
        wrong_copyRange(new AttributedString("abcd").getIterator());
        badCopyRange(new AttributedString("abcd").getIterator());
        wrong_badCopyRange(new AttributedString("abcd").getIterator());
        System.out.println("DONE");
    }

    public static void iterate(String s) {
        //@ assume s.length() == 3;
        AttributedString a = new AttributedString(s);
        AttributedCharacterIterator i = a.getIterator();
        //@ check i.getBeginIndex() == 0;
        //@ check i.getEndIndex() == 3;
        //@ check i.getIndex() == 0;
        i = a.getIterator(null, 1, 2);
        //@ check i.getIndex() == 1;
        //@ check i.getEndIndex() == 2;
    }

    public static void add(String s) {
        //@ assume s.length() == 3;
        AttributedString a = new AttributedString(s);
        a.addAttribute(Attribute.LANGUAGE, null);
        a.addAttribute(Attribute.READING, "x", 1, 3);
        AttributedCharacterIterator i = a.getIterator(new Attribute[]{ Attribute.READING });
        //@ check i.getEndIndex() == 3;
        AttributedString b = new AttributedString(i, 1, 3);
        AttributedCharacterIterator j = b.getIterator();
        //@ check j.getEndIndex() == 2;
    }

    public static void emptyText() {
        AttributedString a = new AttributedString("");
        boolean thrown = false;
        try { a.addAttribute(Attribute.LANGUAGE, null); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badRange(String s) {
        //@ assume s.length() == 3;
        AttributedString a = new AttributedString(s);
        boolean thrown = false;
        try { a.addAttribute(Attribute.LANGUAGE, "x", 1, 1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { a.getIterator(null, 2, 4); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_iterate_1(String s) {
        //@ assume s.length() == 3;
        AttributedString a = new AttributedString(s);
        AttributedCharacterIterator i = a.getIterator();
        //@ check i.getBeginIndex() != 0;
    }

    public static void wrong_iterate_2(String s) {
        //@ assume s.length() == 3;
        AttributedString a = new AttributedString(s);
        AttributedCharacterIterator i = a.getIterator();
        //@ check i.getEndIndex() != 3;
    }

    public static void wrong_iterate_3(String s) {
        //@ assume s.length() == 3;
        AttributedString a = new AttributedString(s);
        AttributedCharacterIterator i = a.getIterator();
        //@ check i.getIndex() != 0;
    }

    public static void wrong_iterate_4(String s) {
        //@ assume s.length() == 3;
        AttributedString a = new AttributedString(s);
        AttributedCharacterIterator i = a.getIterator();
        i = a.getIterator(null, 1, 2);
        //@ check i.getIndex() != 1;
    }

    public static void wrong_iterate_5(String s) {
        //@ assume s.length() == 3;
        AttributedString a = new AttributedString(s);
        AttributedCharacterIterator i = a.getIterator();
        i = a.getIterator(null, 1, 2);
        //@ check i.getEndIndex() != 2;
    }

    public static void wrong_add_1(String s) {
        //@ assume s.length() == 3;
        AttributedString a = new AttributedString(s);
        a.addAttribute(Attribute.LANGUAGE, null);
        a.addAttribute(Attribute.READING, "x", 1, 3);
        AttributedCharacterIterator i = a.getIterator(new Attribute[]{ Attribute.READING });
        //@ check i.getEndIndex() != 3;
    }

    public static void wrong_add_2(String s) {
        //@ assume s.length() == 3;
        AttributedString a = new AttributedString(s);
        a.addAttribute(Attribute.LANGUAGE, null);
        a.addAttribute(Attribute.READING, "x", 1, 3);
        AttributedCharacterIterator i = a.getIterator(new Attribute[]{ Attribute.READING });
        AttributedString b = new AttributedString(i, 1, 3);
        AttributedCharacterIterator j = b.getIterator();
        //@ check j.getEndIndex() != 2;
    }

    public static void wrong_emptyText() {
        AttributedString a = new AttributedString("");
        boolean thrown = false;
        try { a.addAttribute(Attribute.LANGUAGE, null); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badRange_1(String s) {
        //@ assume s.length() == 3;
        AttributedString a = new AttributedString(s);
        boolean thrown = false;
        try { a.addAttribute(Attribute.LANGUAGE, "x", 1, 1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badRange_2(String s) {
        //@ assume s.length() == 3;
        AttributedString a = new AttributedString(s);
        boolean thrown = false;
        try { a.addAttribute(Attribute.LANGUAGE, "x", 1, 1); } catch (IllegalArgumentException e) { thrown = true; }
        thrown = false;
        try { a.getIterator(null, 2, 4); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void withAttributes(java.util.Map<Attribute,?> m) {
        AttributedString a = new AttributedString("abc", m);
        AttributedCharacterIterator i = a.getIterator();
        //@ check i.getEndIndex() == 3;
        a.addAttributes(m, 1, 2);
        boolean thrown = false;
        try { a.addAttributes(m, 2, 4); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void copies(AttributedCharacterIterator t) {
        //@ assume t.getBeginIndex() == 0 & t.getEndIndex() == 4;
        AttributedString a = new AttributedString(t);
        AttributedCharacterIterator i = a.getIterator();
        //@ check i.getEndIndex() == 4;
    }

    public static void copyRange(AttributedCharacterIterator t) {
        //@ assume t.getBeginIndex() == 0 & t.getEndIndex() == 4;
        AttributedString a = new AttributedString(t, 1, 3, null);
        AttributedCharacterIterator i = a.getIterator();
        //@ check i.getEndIndex() == 2;
    }

    public static void badCopyRange(AttributedCharacterIterator t) {
        //@ assume t.getBeginIndex() == 0 & t.getEndIndex() == 4;
        boolean thrown = false;
        try { new AttributedString(t, 1, 9, null); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_withAttributes_1(java.util.Map<Attribute,?> m) {
        AttributedString a = new AttributedString("abc", m);
        AttributedCharacterIterator i = a.getIterator();
        //@ check i.getEndIndex() != 3;
    }

    public static void wrong_withAttributes_2(java.util.Map<Attribute,?> m) {
        AttributedString a = new AttributedString("abc", m);
        AttributedCharacterIterator i = a.getIterator();
        a.addAttributes(m, 1, 2);
        boolean thrown = false;
        try { a.addAttributes(m, 2, 4); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_copies(AttributedCharacterIterator t) {
        //@ assume t.getBeginIndex() == 0 & t.getEndIndex() == 4;
        AttributedString a = new AttributedString(t);
        AttributedCharacterIterator i = a.getIterator();
        //@ check i.getEndIndex() != 4;
    }

    public static void wrong_copyRange(AttributedCharacterIterator t) {
        //@ assume t.getBeginIndex() == 0 & t.getEndIndex() == 4;
        AttributedString a = new AttributedString(t, 1, 3, null);
        AttributedCharacterIterator i = a.getIterator();
        //@ check i.getEndIndex() != 2;
    }

    public static void wrong_badCopyRange(AttributedCharacterIterator t) {
        //@ assume t.getBeginIndex() == 0 & t.getEndIndex() == 4;
        boolean thrown = false;
        try { new AttributedString(t, 1, 9, null); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }
}
