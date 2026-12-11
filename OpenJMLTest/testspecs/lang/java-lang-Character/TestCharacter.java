@org.jmlspecs.annotation.NullableByDefault
public class TestCharacter {

    int x;

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc('a', 'b', 0x1F600);
        wrong_esc('a', 'b', 0x1F600);
        new TestCharacter().escFrame('7');
    }

    public static void esc(char c, char d, int cp) {
        //@ check Character.hashCode(c) == c;
        //@ check Character.compare(c, d) < 0 <==> c < d;
        //@ check Character.isValidCodePoint(0x10FFFF) && !Character.isValidCodePoint(0x110000) && !Character.isValidCodePoint(-1);
        //@ check Character.isBmpCodePoint(c);
        //@ check Character.charCount(c) == 1;
        //@ check Character.isSupplementaryCodePoint(0x1F600) && Character.charCount(0x1F600) == 2;
        //@ check Character.isHighSurrogate('\uD83D') && Character.isLowSurrogate('\uDE00');
        //@ check Character.isSurrogatePair('\uD83D', '\uDE00') && !Character.isSurrogatePair('a', '\uDE00');
        //@ check Character.toCodePoint('\uD83D', '\uDE00') == 0x1F600;
        //@ check Character.highSurrogate(0x1F600) == '\uD83D' && Character.lowSurrogate(0x1F600) == '\uDE00';
        //@ check Character.reverseBytes('Ă') == 'ȁ';
        char[] a = Character.toChars(0x1F600);
        //@ check a.length == 2 && a[0] == '\uD83D' && a[1] == '\uDE00';
        //@ check Character.codePointAt(a, 0) == 0x1F600;
        //@ check Character.codePointBefore(a, 2) == 0x1F600;
        //@ check Character.codePointAt(a, 1) == '\uDE00';
        char[] b = Character.toChars('z');
        //@ check b.length == 1 && b[0] == 'z';
        try {
            Character.toChars(-1);
            //@ check false; // not reached
        } catch (IllegalArgumentException e) {
        }
    }

    // A table-reading query keeps its value across writes outside CharacterData.tables (#1221)
    public void escFrame(char c) {
        boolean dig = Character.isDigit(c);
        int t = Character.getType(c);
        x = 5;
        //@ check dig == Character.isDigit(c);
        //@ check t == Character.getType(c);
    }

    public static void wrong_esc(char c, char d, int cp) {
        //@ check Character.hashCode(c) != c;
        //@ check !(Character.compare(c, d) < 0 <==> c < d);
        //@ check !(Character.isValidCodePoint(0x10FFFF) && !Character.isValidCodePoint(0x110000) && !Character.isValidCodePoint(-1));
        //@ check !Character.isBmpCodePoint(c);
        //@ check Character.charCount(c) != 1;
        //@ check !(Character.isSupplementaryCodePoint(0x1F600) && Character.charCount(0x1F600) == 2);
        //@ check !(Character.isHighSurrogate('\uD83D') && Character.isLowSurrogate('\uDE00'));
        //@ check !(Character.isSurrogatePair('\uD83D', '\uDE00') && !Character.isSurrogatePair('a', '\uDE00'));
        //@ check !(Character.toCodePoint('\uD83D', '\uDE00') == 0x1F600);
        //@ check !(Character.highSurrogate(0x1F600) == '\uD83D' && Character.lowSurrogate(0x1F600) == '\uDE00');
        //@ check !(Character.reverseBytes('Ă') == 'ȁ');
        char[] a = Character.toChars(0x1F600);
        //@ check !(a.length == 2 && a[0] == '\uD83D' && a[1] == '\uDE00');
        //@ check !(Character.codePointAt(a, 0) == 0x1F600);
        //@ check !(Character.codePointBefore(a, 2) == 0x1F600);
        //@ check !(Character.codePointAt(a, 1) == '\uDE00');
        char[] b = Character.toChars('z');
        //@ check !(b.length == 1 && b[0] == 'z');
        try {
            Character.toChars(-1);
            //@ check false; // not reached
        } catch (IllegalArgumentException e) {
        }
    }
}
