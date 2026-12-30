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
        fromArray();
        wrong_fromArray_1();
        wrong_fromArray_2();
        wrong_fromArray_3();
        fromIterator(new AttributedString("abcd").getIterator());
        wrong_fromIterator(new AttributedString("abcd").getIterator());
        runs(new Bidi("abc", Bidi.DIRECTION_LEFT_TO_RIGHT));
        wrong_runs_1(new Bidi("abc", Bidi.DIRECTION_LEFT_TO_RIGHT));
        wrong_runs_2(new Bidi("abc", Bidi.DIRECTION_LEFT_TO_RIGHT));
        wrong_runs_3(new Bidi("abc", Bidi.DIRECTION_LEFT_TO_RIGHT));
        wrong_runs_4(new Bidi("abc", Bidi.DIRECTION_LEFT_TO_RIGHT));
        reorder();
        wrong_reorder_1();
        wrong_reorder_2();
        wrong_reorder_3();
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

    public static void fromArray() {
        Bidi b = new Bidi(new char[]{'a', 'b', 'c', 'd'}, 1, null, 0, 3, Bidi.DIRECTION_LEFT_TO_RIGHT);
        int n = b.getLength();
        //@ check n == 3;
        boolean thrown = false;
        try { new Bidi(new char[4], 2, null, 0, 3, Bidi.DIRECTION_LEFT_TO_RIGHT); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { new Bidi(new char[4], 0, new byte[2], 0, 3, Bidi.DIRECTION_LEFT_TO_RIGHT); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void fromIterator(AttributedCharacterIterator t) {
        //@ assume t.getBeginIndex() == 0 & t.getEndIndex() == 4;
        Bidi b = new Bidi(t);
        int n = b.getLength();
        //@ check n == 4;
    }

    public static void runs(Bidi b) {
        boolean l = b.baseIsLeftToRight();
        int k = b.getBaseLevel();
        //@ check l == (k % 2 == 0);
        if (b.getRunCount() == 0) return;
        int e = b.getRunLimit(0), v = b.getRunLevel(0);
        //@ check e <= b.getLength();
        //@ check v >= 0;
        String s = b.toString();
        //@ check s != null;
    }

    public static void reorder() {
        /*@ nullable */ Object[] a = new /*@ nullable */ Object[]{"x", "y", null};
        Bidi.reorderVisually(new byte[]{1, 1, 0}, 0, a, 0, 3);
        //@ check a.length == 3;
        boolean thrown = false;
        try { Bidi.reorderVisually(new byte[3], 0, a, 1, 3); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { Bidi.reorderVisually(new byte[2], 0, a, 0, 3); } catch (ArrayIndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_fromArray_1() {
        Bidi b = new Bidi(new char[]{'a', 'b', 'c', 'd'}, 1, null, 0, 3, Bidi.DIRECTION_LEFT_TO_RIGHT);
        int n = b.getLength();
        //@ check n != 3;
    }

    public static void wrong_fromArray_2() {
        Bidi b = new Bidi(new char[]{'a', 'b', 'c', 'd'}, 1, null, 0, 3, Bidi.DIRECTION_LEFT_TO_RIGHT);
        int n = b.getLength();
        boolean thrown = false;
        try { new Bidi(new char[4], 2, null, 0, 3, Bidi.DIRECTION_LEFT_TO_RIGHT); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_fromArray_3() {
        Bidi b = new Bidi(new char[]{'a', 'b', 'c', 'd'}, 1, null, 0, 3, Bidi.DIRECTION_LEFT_TO_RIGHT);
        int n = b.getLength();
        boolean thrown = false;
        try { new Bidi(new char[4], 2, null, 0, 3, Bidi.DIRECTION_LEFT_TO_RIGHT); } catch (IllegalArgumentException e) { thrown = true; }
        thrown = false;
        try { new Bidi(new char[4], 0, new byte[2], 0, 3, Bidi.DIRECTION_LEFT_TO_RIGHT); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_fromIterator(AttributedCharacterIterator t) {
        //@ assume t.getBeginIndex() == 0 & t.getEndIndex() == 4;
        Bidi b = new Bidi(t);
        int n = b.getLength();
        //@ check n != 4;
    }

    public static void wrong_runs_1(Bidi b) {
        boolean l = b.baseIsLeftToRight();
        int k = b.getBaseLevel();
        //@ check !(l == (k % 2 == 0));
    }

    public static void wrong_runs_2(Bidi b) {
        boolean l = b.baseIsLeftToRight();
        int k = b.getBaseLevel();
        if (b.getRunCount() == 0) return;
        int e = b.getRunLimit(0), v = b.getRunLevel(0);
        //@ check !(e <= b.getLength());
    }

    public static void wrong_runs_3(Bidi b) {
        boolean l = b.baseIsLeftToRight();
        int k = b.getBaseLevel();
        if (b.getRunCount() == 0) return;
        int e = b.getRunLimit(0), v = b.getRunLevel(0);
        //@ check !(v >= 0);
    }

    public static void wrong_runs_4(Bidi b) {
        boolean l = b.baseIsLeftToRight();
        int k = b.getBaseLevel();
        if (b.getRunCount() == 0) return;
        int e = b.getRunLimit(0), v = b.getRunLevel(0);
        String s = b.toString();
        //@ check s == null;
    }

    public static void wrong_reorder_1() {
        /*@ nullable */ Object[] a = new /*@ nullable */ Object[]{"x", "y", null};
        Bidi.reorderVisually(new byte[]{1, 1, 0}, 0, a, 0, 3);
        //@ check a.length != 3;
    }

    public static void wrong_reorder_2() {
        /*@ nullable */ Object[] a = new /*@ nullable */ Object[]{"x", "y", null};
        Bidi.reorderVisually(new byte[]{1, 1, 0}, 0, a, 0, 3);
        boolean thrown = false;
        try { Bidi.reorderVisually(new byte[3], 0, a, 1, 3); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_reorder_3() {
        /*@ nullable */ Object[] a = new /*@ nullable */ Object[]{"x", "y", null};
        Bidi.reorderVisually(new byte[]{1, 1, 0}, 0, a, 0, 3);
        boolean thrown = false;
        try { Bidi.reorderVisually(new byte[3], 0, a, 1, 3); } catch (IllegalArgumentException e) { thrown = true; }
        thrown = false;
        try { Bidi.reorderVisually(new byte[2], 0, a, 0, 3); } catch (ArrayIndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }
}
