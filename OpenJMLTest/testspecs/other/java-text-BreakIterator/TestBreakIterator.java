import java.text.*;
import java.util.Locale;

public class TestBreakIterator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        move(BreakIterator.getWordInstance(Locale.ROOT));
        wrong_move_1(BreakIterator.getWordInstance(Locale.ROOT));
        wrong_move_2(BreakIterator.getWordInstance(Locale.ROOT));
        wrong_move_3(BreakIterator.getWordInstance(Locale.ROOT));
        wrong_move_4(BreakIterator.getWordInstance(Locale.ROOT));
        wrong_move_5(BreakIterator.getWordInstance(Locale.ROOT));
        around(BreakIterator.getWordInstance(Locale.ROOT));
        wrong_around_1(BreakIterator.getWordInstance(Locale.ROOT));
        wrong_around_2(BreakIterator.getWordInstance(Locale.ROOT));
        wrong_around_3(BreakIterator.getWordInstance(Locale.ROOT));
        instances();
        wrong_instances_1();
        wrong_instances_2();
        wrong_instances_3();
        wrong_instances_4();
        forLocale();
        wrong_forLocale_1();
        wrong_forLocale_2();
        textFromIterator(BreakIterator.getWordInstance(Locale.ROOT), new StringCharacterIterator("ab cd"));
        wrong_textFromIterator(BreakIterator.getWordInstance(Locale.ROOT), new StringCharacterIterator("ab cd"));
        subclass();
        wrong_subclass();
        System.out.println("DONE");
    }

    static class MyIterator extends BreakIterator {
        public int first() { return current(); }
        public int last() { return current(); }
        public int next(int n) { return DONE; }
        public int next() { return DONE; }
        public int previous() { return DONE; }
        public int following(int offset) { return DONE; }
        //@ also public normal_behavior
        //@   ensures \result == 0;
        //@ spec_pure
        public int current() { return 0; }
        public CharacterIterator getText() { return new StringCharacterIterator(""); }
        public void setText(CharacterIterator newText) { }
    }

    public static void move(BreakIterator b) {
        b.setText("ab cd");
        int n = b.first();
        //@ check n == b.current();
        n = b.next();
        //@ check n == BreakIterator.DONE || n == b.current();
        n = b.next(2);
        //@ check n == BreakIterator.DONE || n == b.current();
        n = b.previous();
        //@ check n == BreakIterator.DONE || n == b.current();
        n = b.last();
        //@ check n == b.current();
    }

    public static void around(BreakIterator b) {
        b.setText("ab cd");
        int n = b.following(1);
        //@ check n == BreakIterator.DONE || n > 1;
        n = b.preceding(3);
        //@ check n < 3;
        boolean x = b.isBoundary(2);
        CharacterIterator i = b.getText();
        //@ check i != null;
    }

    public static void instances() {
        BreakIterator a = BreakIterator.getWordInstance(), b = BreakIterator.getLineInstance();
        //@ check a != b;
        a = BreakIterator.getCharacterInstance();
        b = BreakIterator.getSentenceInstance();
        //@ check a != b;
        Object c = a.clone();
        //@ check c != a;
        Locale[] l = BreakIterator.getAvailableLocales();
        //@ check l != null;
    }

    public static void wrong_move_1(BreakIterator b) {
        b.setText("ab cd");
        int n = b.first();
        //@ check n != b.current();
    }

    public static void wrong_move_2(BreakIterator b) {
        b.setText("ab cd");
        int n = b.first();
        n = b.next();
        //@ check !(n == BreakIterator.DONE || n == b.current());
    }

    public static void wrong_move_3(BreakIterator b) {
        b.setText("ab cd");
        int n = b.first();
        n = b.next();
        n = b.next(2);
        //@ check !(n == BreakIterator.DONE || n == b.current());
    }

    public static void wrong_move_4(BreakIterator b) {
        b.setText("ab cd");
        int n = b.first();
        n = b.next();
        n = b.next(2);
        n = b.previous();
        //@ check !(n == BreakIterator.DONE || n == b.current());
    }

    public static void wrong_move_5(BreakIterator b) {
        b.setText("ab cd");
        int n = b.first();
        n = b.next();
        n = b.next(2);
        n = b.previous();
        n = b.last();
        //@ check n != b.current();
    }

    public static void wrong_around_1(BreakIterator b) {
        b.setText("ab cd");
        int n = b.following(1);
        //@ check !(n == BreakIterator.DONE || n > 1);
    }

    public static void wrong_around_2(BreakIterator b) {
        b.setText("ab cd");
        int n = b.following(1);
        n = b.preceding(3);
        //@ check !(n < 3);
    }

    public static void wrong_around_3(BreakIterator b) {
        b.setText("ab cd");
        int n = b.following(1);
        n = b.preceding(3);
        boolean x = b.isBoundary(2);
        CharacterIterator i = b.getText();
        //@ check i == null;
    }

    public static void wrong_instances_1() {
        BreakIterator a = BreakIterator.getWordInstance(), b = BreakIterator.getLineInstance();
        //@ check a == b;
    }

    public static void wrong_instances_2() {
        BreakIterator a = BreakIterator.getWordInstance(), b = BreakIterator.getLineInstance();
        a = BreakIterator.getCharacterInstance();
        b = BreakIterator.getSentenceInstance();
        //@ check a == b;
    }

    public static void wrong_instances_3() {
        BreakIterator a = BreakIterator.getWordInstance(), b = BreakIterator.getLineInstance();
        a = BreakIterator.getCharacterInstance();
        b = BreakIterator.getSentenceInstance();
        Object c = a.clone();
        //@ check c == a;
    }

    public static void wrong_instances_4() {
        BreakIterator a = BreakIterator.getWordInstance(), b = BreakIterator.getLineInstance();
        a = BreakIterator.getCharacterInstance();
        b = BreakIterator.getSentenceInstance();
        Object c = a.clone();
        Locale[] l = BreakIterator.getAvailableLocales();
        //@ check l == null;
    }

    public static void forLocale() {
        BreakIterator a = BreakIterator.getCharacterInstance(Locale.US), b = BreakIterator.getLineInstance(Locale.US), c = BreakIterator.getSentenceInstance(Locale.US);
        //@ check a != b;
        //@ check b != c;
    }

    public static void textFromIterator(BreakIterator b, CharacterIterator t) {
        b.setText(t);
        int n = b.first();
        //@ check n == b.current();
    }

    public static void subclass() {
        BreakIterator b = new MyIterator();
        int n = b.first();
        //@ check n == b.current();
    }

    public static void wrong_forLocale_1() {
        BreakIterator a = BreakIterator.getCharacterInstance(Locale.US), b = BreakIterator.getLineInstance(Locale.US), c = BreakIterator.getSentenceInstance(Locale.US);
        //@ check a == b;
    }

    public static void wrong_forLocale_2() {
        BreakIterator a = BreakIterator.getCharacterInstance(Locale.US), b = BreakIterator.getLineInstance(Locale.US), c = BreakIterator.getSentenceInstance(Locale.US);
        //@ check b == c;
    }

    public static void wrong_textFromIterator(BreakIterator b, CharacterIterator t) {
        b.setText(t);
        int n = b.first();
        //@ check n != b.current();
    }

    public static void wrong_subclass() {
        BreakIterator b = new MyIterator();
        int n = b.first();
        //@ check n != b.current();
    }
}
