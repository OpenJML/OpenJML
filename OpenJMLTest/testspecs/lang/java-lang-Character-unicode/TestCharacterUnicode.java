import java.lang.*;
import java.util.*;

public class TestCharacterUnicode {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        blocks('a');
        badBlock();
        badScript();
        toChars(new char[4]);
        toCharsRest(new char[4]);
        toCharsOut(new char[4]);
        toCharsShort(new char[4]);
        toCharsInvalid(new char[4]);
        toCharsNull(null);
        constant('a');
        System.out.println("DONE");
    }

    public static void blocks(int c) {
        //@ assume Character.isValidCodePoint(c);
        /*@ nullable */ Character.UnicodeBlock b = Character.UnicodeBlock.of(c);
        Character.UnicodeScript s = Character.UnicodeScript.of(c);
        /*@ nullable */ Character.UnicodeBlock d = Character.UnicodeBlock.of('a');
        //@ check s != null && Character.UnicodeBlock.BASIC_LATIN != null;
    }

    public static void badBlock() {
        try {
            Character.UnicodeBlock.of(-1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badScript() {
        try {
            Character.UnicodeScript.of(-1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void toChars(char[] a) {
        //@ assume a.length >= 4;
        int n = Character.toChars('x', a, 1);
        int m = Character.toChars(0x10000, a, 2);
        //@ check n == 1 && m == 2 && a[1] == 'x' && a[2] == Character.highSurrogate(0x10000) && a[3] == Character.lowSurrogate(0x10000);
    }

    public static void toCharsRest(char[] a) {
        //@ assume a.length >= 4;
        char b = a[0];
        char d = a[2];
        Character.toChars('x', a, 1);
        //@ check a[0] == b && a[2] == d;
    }

    public static void toCharsOut(char[] a) {
        //@ assume a.length < 100;
        try {
            Character.toChars('x', a, a.length);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void toCharsShort(char[] a) {
        //@ assume 0 < a.length < 100;
        try {
            Character.toChars(0x10000, a, a.length - 1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void toCharsInvalid(char[] a) {
        try {
            Character.toChars(-1, a, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void toCharsNull(char /*@ nullable */ [] z) {
        //@ assume z == null;
        try {
            Character.toChars('x', z, 0);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void constant(Character x) {
        boolean b = x.describeConstable().isPresent();
        //@ check b;
    }
}
