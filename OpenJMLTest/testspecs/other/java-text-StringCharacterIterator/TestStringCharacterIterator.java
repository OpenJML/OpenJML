import java.text.CharacterIterator;
import java.text.StringCharacterIterator;

public class TestStringCharacterIterator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        walkForward();
        wrong_walkForward_1();
        wrong_walkForward_2();
        wrong_walkForward_3();
        wrong_walkForward_4();
        wrong_walkForward_5();
        walkBack();
        wrong_walkBack_1();
        wrong_walkBack_2();
        wrong_walkBack_3();
        wrong_walkBack_4();
        empty();
        wrong_empty_1();
        wrong_empty_2();
        setText();
        wrong_setText_1();
        wrong_setText_2();
        equality();
        wrong_equality_1();
        wrong_equality_2();
        exceptions();
        wrong_exceptions();
        copy();
        wrong_copy();
        nullText(new StringCharacterIterator("a"));
        sameHash(new StringCharacterIterator("abc"));
        System.out.println("DONE");
    }

    public static void construct() {
        StringCharacterIterator it = new StringCharacterIterator("abcd");
        //@ check it.getBeginIndex() == 0 && it.getEndIndex() == 4 && it.getIndex() == 0;
        StringCharacterIterator it2 = new StringCharacterIterator("abcd", 1, 3, 2);
        //@ check it2.getBeginIndex() == 1 && it2.getEndIndex() == 3 && it2.getIndex() == 2;
        StringCharacterIterator it3 = new StringCharacterIterator("abcd", 4);
        //@ check it3.getIndex() == 4 && it3.current() == CharacterIterator.DONE;
    }

    public static void walkForward() {
        StringCharacterIterator it = new StringCharacterIterator("xyz");
        char c = it.first();
        //@ check c == 'x' && it.getIndex() == 0;
        c = it.next();
        //@ check c == 'y' && it.getIndex() == 1;
        c = it.next();
        //@ check c == 'z' && it.getIndex() == 2;
        c = it.next();
        //@ check c == CharacterIterator.DONE && it.getIndex() == 3;
        c = it.next();
        //@ check c == CharacterIterator.DONE && it.getIndex() == 3;
    }

    public static void walkBack() {
        StringCharacterIterator it = new StringCharacterIterator("xyz", 3);
        char c = it.previous();
        //@ check c == 'z' && it.getIndex() == 2;
        c = it.last();
        //@ check c == 'z' && it.getIndex() == 2;
        c = it.setIndex(0);
        //@ check c == 'x';
        c = it.previous();
        //@ check c == CharacterIterator.DONE && it.getIndex() == 0;
    }

    public static void empty() {
        StringCharacterIterator it = new StringCharacterIterator("");
        char c = it.first();
        //@ check c == CharacterIterator.DONE;
        c = it.last();
        //@ check c == CharacterIterator.DONE && it.getIndex() == 0;
    }

    public static void setText() {
        StringCharacterIterator it = new StringCharacterIterator("abc", 2);
        it.setText("hello");
        //@ check it.getBeginIndex() == 0 && it.getEndIndex() == 5 && it.getIndex() == 0;
        //@ check it.current() == 'h';
    }

    public static void equality() {
        StringCharacterIterator it = new StringCharacterIterator("abc");
        //@ check it.equals(it);
        //@ check !it.equals("abc");
    }

    public static void exceptions() {
        try {
            new StringCharacterIterator("abc", 5);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        try {
            new StringCharacterIterator("abc", 2, 1, 1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        try {
            new StringCharacterIterator(null, 0, 0, 0);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
        StringCharacterIterator it = new StringCharacterIterator("abc");
        try {
            it.setIndex(4);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        //@ check it.getIndex() == 0;
    }

    public static void wrong_construct_1() {
        StringCharacterIterator it = new StringCharacterIterator("abcd");
        //@ check !(it.getBeginIndex() == 0 && it.getEndIndex() == 4 && it.getIndex() == 0);
    }

    public static void wrong_construct_2() {
        StringCharacterIterator it2 = new StringCharacterIterator("abcd", 1, 3, 2);
        //@ check !(it2.getBeginIndex() == 1 && it2.getEndIndex() == 3 && it2.getIndex() == 2);
    }

    public static void wrong_construct_3() {
        StringCharacterIterator it3 = new StringCharacterIterator("abcd", 4);
        //@ check !(it3.getIndex() == 4 && it3.current() == CharacterIterator.DONE);
    }

    public static void wrong_walkForward_1() {
        StringCharacterIterator it = new StringCharacterIterator("xyz");
        char c = it.first();
        //@ check !(c == 'x' && it.getIndex() == 0);
    }

    public static void wrong_walkForward_2() {
        StringCharacterIterator it = new StringCharacterIterator("xyz");
        char c = it.first();
        c = it.next();
        //@ check !(c == 'y' && it.getIndex() == 1);
    }

    public static void wrong_walkForward_3() {
        StringCharacterIterator it = new StringCharacterIterator("xyz");
        char c = it.first();
        c = it.next();
        c = it.next();
        //@ check !(c == 'z' && it.getIndex() == 2);
    }

    public static void wrong_walkForward_4() {
        StringCharacterIterator it = new StringCharacterIterator("xyz");
        char c = it.first();
        c = it.next();
        c = it.next();
        c = it.next();
        //@ check !(c == CharacterIterator.DONE && it.getIndex() == 3);
    }

    public static void wrong_walkForward_5() {
        StringCharacterIterator it = new StringCharacterIterator("xyz");
        char c = it.first();
        c = it.next();
        c = it.next();
        c = it.next();
        c = it.next();
        //@ check !(c == CharacterIterator.DONE && it.getIndex() == 3);
    }

    public static void wrong_walkBack_1() {
        StringCharacterIterator it = new StringCharacterIterator("xyz", 3);
        char c = it.previous();
        //@ check !(c == 'z' && it.getIndex() == 2);
    }

    public static void wrong_walkBack_2() {
        StringCharacterIterator it = new StringCharacterIterator("xyz", 3);
        char c = it.previous();
        c = it.last();
        //@ check !(c == 'z' && it.getIndex() == 2);
    }

    public static void wrong_walkBack_3() {
        StringCharacterIterator it = new StringCharacterIterator("xyz", 3);
        char c = it.previous();
        c = it.last();
        c = it.setIndex(0);
        //@ check !(c == 'x');
    }

    public static void wrong_walkBack_4() {
        StringCharacterIterator it = new StringCharacterIterator("xyz", 3);
        char c = it.previous();
        c = it.last();
        c = it.setIndex(0);
        c = it.previous();
        //@ check !(c == CharacterIterator.DONE && it.getIndex() == 0);
    }

    public static void wrong_empty_1() {
        StringCharacterIterator it = new StringCharacterIterator("");
        char c = it.first();
        //@ check c != CharacterIterator.DONE;
    }

    public static void wrong_empty_2() {
        StringCharacterIterator it = new StringCharacterIterator("");
        char c = it.first();
        c = it.last();
        //@ check !(c == CharacterIterator.DONE && it.getIndex() == 0);
    }

    public static void wrong_setText_1() {
        StringCharacterIterator it = new StringCharacterIterator("abc", 2);
        it.setText("hello");
        //@ check !(it.getBeginIndex() == 0 && it.getEndIndex() == 5 && it.getIndex() == 0);
    }

    public static void wrong_setText_2() {
        StringCharacterIterator it = new StringCharacterIterator("abc", 2);
        it.setText("hello");
        //@ check !(it.current() == 'h');
    }

    public static void wrong_equality_1() {
        StringCharacterIterator it = new StringCharacterIterator("abc");
        //@ check !it.equals(it);
    }

    public static void wrong_equality_2() {
        StringCharacterIterator it = new StringCharacterIterator("abc");
        //@ check !(!it.equals("abc"));
    }

    public static void wrong_exceptions() {
        try {
            new StringCharacterIterator("abc", 5);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        try {
            new StringCharacterIterator("abc", 2, 1, 1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        try {
            new StringCharacterIterator(null, 0, 0, 0);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
        StringCharacterIterator it = new StringCharacterIterator("abc");
        try {
            it.setIndex(4);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        //@ check it.getIndex() != 0;
    }

    public static void copy() {
        StringCharacterIterator it = new StringCharacterIterator("abcd", 2);
        CharacterIterator c = (CharacterIterator)it.clone();
        //@ check c != it;
        //@ check c.getIndex() == 2 & c.getEndIndex() == 4;
    }

    public static void wrong_copy() {
        StringCharacterIterator it = new StringCharacterIterator("abcd", 2);
        CharacterIterator c = (CharacterIterator)it.clone();
        //@ check c.getIndex() == 1; // ERROR
    }

    public static void nullText(StringCharacterIterator i) {
        boolean t = false;
        try { i.setText(null); } catch (NullPointerException e) { t = true; }
        //@ check t;
    }

    public static void sameHash(StringCharacterIterator x) {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }
}
