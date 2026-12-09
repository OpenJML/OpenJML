import java.text.CharacterIterator;
import java.text.StringCharacterIterator;

// Calls go through the interface type, so only CharacterIterator's specifications are used.
public class TestCharacterIterator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        ends(new StringCharacterIterator("abc"));
        wrong_ends(new StringCharacterIterator("abc"));
        ends(new StringCharacterIterator(""));
        wrong_ends(new StringCharacterIterator(""));
        stepping(new StringCharacterIterator("abc"));
        wrong_stepping(new StringCharacterIterator("abc"));
        positions(new StringCharacterIterator("abcdef", 1, 4, 2));
        wrong_positions(new StringCharacterIterator("abcdef", 1, 4, 2));
        System.out.println("DONE");
    }

    public static void ends(CharacterIterator it) {
        char c = it.first();
        //@ check it.getIndex() == it.getBeginIndex() && c == it.current();
        char d = it.last();
        //@ check it.getBeginIndex() == it.getEndIndex() ==> (it.getIndex() == it.getEndIndex() && d == CharacterIterator.DONE);
        //@ check it.getBeginIndex() != it.getEndIndex() ==> it.getIndex() == it.getEndIndex() - 1;
    }

    public static void stepping(CharacterIterator it) {
        it.first();
        int b = it.getBeginIndex();
        int e = it.getEndIndex();
        char c = it.next();
        //@ check b < e - 1 ==> it.getIndex() == b + 1;
        //@ check b >= e - 1 ==> (it.getIndex() == e && c == CharacterIterator.DONE);
        it.setIndex(b);
        c = it.previous();
        //@ check c == CharacterIterator.DONE && it.getIndex() == b;
    }

    public static void positions(CharacterIterator it) {
        int b = it.getBeginIndex();
        int e = it.getEndIndex();
        //@ check b <= it.getIndex() && it.getIndex() <= e;
        it.setIndex(e);
        //@ check it.current() == CharacterIterator.DONE;
        if (e < Integer.MAX_VALUE) {
            try {
                it.setIndex(e + 1);
                //@ unreachable;
            } catch (IllegalArgumentException ex) {
            }
        }
        //@ check it.getIndex() == e;
    }

    public static void wrong_ends(CharacterIterator it) {
        char c = it.first();
        //@ check !(it.getIndex() == it.getBeginIndex() && c == it.current());
        char d = it.last();
        //@ check !(it.getBeginIndex() == it.getEndIndex() ==> (it.getIndex() == it.getEndIndex() && d == CharacterIterator.DONE));
        //@ check !(it.getBeginIndex() != it.getEndIndex() ==> it.getIndex() == it.getEndIndex() - 1);
    }

    public static void wrong_stepping(CharacterIterator it) {
        it.first();
        int b = it.getBeginIndex();
        int e = it.getEndIndex();
        char c = it.next();
        //@ check !(b < e - 1 ==> it.getIndex() == b + 1);
        //@ check !(b >= e - 1 ==> (it.getIndex() == e && c == CharacterIterator.DONE));
        it.setIndex(b);
        c = it.previous();
        //@ check !(c == CharacterIterator.DONE && it.getIndex() == b);
    }

    public static void wrong_positions(CharacterIterator it) {
        int b = it.getBeginIndex();
        int e = it.getEndIndex();
        //@ check !(b <= it.getIndex() && it.getIndex() <= e);
        it.setIndex(e);
        //@ check it.current() != CharacterIterator.DONE;
        if (e < Integer.MAX_VALUE) {
            try {
                it.setIndex(e + 1);
                //@ unreachable;
            } catch (IllegalArgumentException ex) {
            }
        }
        //@ check it.getIndex() != e;
    }
}
