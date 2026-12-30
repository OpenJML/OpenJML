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
}
