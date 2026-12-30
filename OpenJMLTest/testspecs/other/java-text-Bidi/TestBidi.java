import java.text.*;

public class TestBidi {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        direction(new Bidi("abc", Bidi.DIRECTION_LEFT_TO_RIGHT));
        wrong_direction_1(new Bidi("abc", Bidi.DIRECTION_LEFT_TO_RIGHT));
        wrong_direction_2(new Bidi("abc", Bidi.DIRECTION_LEFT_TO_RIGHT));
        wrong_direction_3(new Bidi("abc", Bidi.DIRECTION_LEFT_TO_RIGHT));
        wrong_direction_4(new Bidi("abc", Bidi.DIRECTION_LEFT_TO_RIGHT));
        badRange(new char[4]);
        wrong_badRange(new char[4]);
        System.out.println("DONE");
    }

    public static void construct() {
        Bidi b = new Bidi("abc", Bidi.DIRECTION_LEFT_TO_RIGHT);
        int n = b.getLength();
        //@ check n == 3;
        Bidi c = b.createLineBidi(1, 3);
        n = c.getLength();
        //@ check n == 2;
    }

    public static void direction(Bidi b) {
        boolean m = b.isMixed(), l = b.isLeftToRight(), r = b.isRightToLeft();
        //@ check !(l & r);
        //@ check !(m & l);
        int i = b.getLevelAt(-1), k = b.getBaseLevel();
        //@ check i == k;
        if (b.getRunCount() > 0) {
            int s = b.getRunStart(0);
            //@ check s >= 0;
        }
    }

    public static void badRange(char[] a) {
        if (a.length != 4) return;
        boolean thrown = false;
        try { Bidi.requiresBidi(a, 3, 5); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_construct_1() {
        Bidi b = new Bidi("abc", Bidi.DIRECTION_LEFT_TO_RIGHT);
        int n = b.getLength();
        //@ check n != 3;
    }

    public static void wrong_construct_2() {
        Bidi b = new Bidi("abc", Bidi.DIRECTION_LEFT_TO_RIGHT);
        int n = b.getLength();
        Bidi c = b.createLineBidi(1, 3);
        n = c.getLength();
        //@ check n != 2;
    }

    public static void wrong_direction_1(Bidi b) {
        boolean m = b.isMixed(), l = b.isLeftToRight(), r = b.isRightToLeft();
        //@ check !(!(l & r));
    }

    public static void wrong_direction_2(Bidi b) {
        boolean m = b.isMixed(), l = b.isLeftToRight(), r = b.isRightToLeft();
        //@ check !(!(m & l));
    }

    public static void wrong_direction_3(Bidi b) {
        boolean m = b.isMixed(), l = b.isLeftToRight(), r = b.isRightToLeft();
        int i = b.getLevelAt(-1), k = b.getBaseLevel();
        //@ check i != k;
    }

    public static void wrong_direction_4(Bidi b) {
        boolean m = b.isMixed(), l = b.isLeftToRight(), r = b.isRightToLeft();
        int i = b.getLevelAt(-1), k = b.getBaseLevel();
        if (b.getRunCount() > 0) {
            int s = b.getRunStart(0);
            //@ check !(s >= 0);
        }
    }

    public static void wrong_badRange(char[] a) {
        if (a.length != 4) return;
        boolean thrown = false;
        try { Bidi.requiresBidi(a, 3, 5); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }
}
