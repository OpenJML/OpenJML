import java.util.*;

public class TestBitSetBits {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        set(sample(), 5);
        setOther(sample());
        setValue(sample(), 5, true);
        clear(sample(), 5);
        flip(sample(), 5);
        setClear(sample());
        setRange(sample(), 2, 6);
        setRangeValue(sample(), 2, 6, false);
        clearRange(sample(), 2, 6);
        flipRange(sample(), 2, 6);
        emptyRange(sample());
        and(sample(), new BitSet(), 1);
        nextSet(sample(), 2);
        nextSetNone();
        nextClear(sample(), 1);
        clone(sample());
        badSet(sample());
        badSetValue(sample());
        badClear(sample());
        badFlip(sample());
        badNextSet(sample());
        badNextClear(sample());
        badSetRange(sample());
        badSetRangeValue(sample());
        badClearRange(sample());
        badFlipRange(sample());
        andNull(sample(), null);
        System.out.println("DONE");
    }

    static BitSet sample() {
        BitSet s = new BitSet();
        s.set(1);
        s.set(3);
        return s;
    }

    public static void set(BitSet s, int i) {
        //@ assume i >= 0;
        boolean x = s.get(i);
        int n = s.cardinality();
        s.set(i);
        boolean a = s.get(i);
        int m = s.cardinality();
        //@ check a && m == n + (x ? 0 : 1);
    }

    public static void setOther(BitSet s) {
        boolean x = s.get(1);
        s.set(2);
        boolean a = s.get(1);
        //@ check a == x;
    }

    public static void setValue(BitSet s, int i, boolean v) {
        //@ assume i >= 0;
        s.set(i, v);
        boolean a = s.get(i);
        //@ check a == v;
    }

    public static void clear(BitSet s, int i) {
        //@ assume i >= 0;
        int n = s.cardinality();
        s.clear(i);
        boolean a = s.get(i);
        int m = s.cardinality();
        //@ check !a && m <= n;
    }

    public static void flip(BitSet s, int i) {
        //@ assume i >= 0;
        boolean x = s.get(i);
        int n = s.cardinality();
        s.flip(i);
        boolean a = s.get(i);
        int m = s.cardinality();
        //@ check a != x && m == (x ? n - 1 : n + 1);
    }

    public static void setClear(BitSet s) {
        s.set(4);
        s.set(6);
        s.clear(4);
        boolean a = s.get(4);
        boolean b = s.get(6);
        //@ check !a && b;
    }

    public static void setRange(BitSet s, int i, int j) {
        //@ assume 0 <= i < j < 1000;
        boolean x = s.get(j);
        s.set(i, j);
        boolean a = s.get(i);
        boolean b = s.get(j - 1);
        boolean c = s.get(j);
        int n = s.cardinality();
        //@ check a && b && c == x && n >= j - i;
    }

    public static void setRangeValue(BitSet s, int i, int j, boolean v) {
        //@ assume 0 <= i < j < 1000;
        s.set(i, j, v);
        boolean a = s.get(i);
        //@ check a == v;
    }

    public static void clearRange(BitSet s, int i, int j) {
        //@ assume 0 <= i < j < 1000;
        int n = s.cardinality();
        s.clear(i, j);
        boolean a = s.get(i);
        boolean b = s.get(j - 1);
        int m = s.cardinality();
        //@ check !a && !b && m <= n;
    }

    public static void flipRange(BitSet s, int i, int j) {
        //@ assume 0 <= i < j < 1000;
        boolean x = s.get(i);
        boolean y = s.get(j);
        s.flip(i, j);
        boolean a = s.get(i);
        boolean b = s.get(j);
        //@ check a != x && b == y;
    }

    public static void emptyRange(BitSet s) {
        boolean x = s.get(3);
        s.flip(3, 3);
        boolean a = s.get(3);
        //@ check a == x;
    }

    public static void and(BitSet s, BitSet r, int i) {
        //@ assume i >= 0;
        //@ assume s != r;
        boolean x = s.get(i);
        boolean y = r.get(i);
        s.and(r);
        boolean a = s.get(i);
        //@ check a == (x && y);
    }

    public static void nextSet(BitSet s, int i) {
        //@ assume i >= 0;
        int k = s.nextSetBit(i);
        boolean a = k != -1 && s.get(k);
        boolean b = s.get(i);
        //@ check k == -1 && !b || a && k >= i;
    }

    public static void nextSetNone() {
        BitSet s = new BitSet();
        int k = s.nextSetBit(0);
        //@ check k == -1;
    }

    public static void nextClear(BitSet s, int i) {
        //@ assume i >= 0;
        //-RAC@ assume !BitSet.isSet(s.content, Integer.MAX_VALUE);
        int k = s.nextClearBit(i);
        boolean a = k >= 0 && s.get(k);
        boolean b = s.get(i);
        //@ check k >= i && !a && (b || k == i);
    }

    public static void clone(BitSet s) {
        boolean x = s.get(1);
        BitSet c = (BitSet)s.clone();
        boolean a = c.get(1);
        int n = c.cardinality();
        //@ check c != s && a == x && n == s.cardinality();
    }

    public static void badSet(BitSet s) {
        try {
            s.set(-1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void badSetValue(BitSet s) {
        try {
            s.set(-1, true);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void badClear(BitSet s) {
        try {
            s.clear(-1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void badFlip(BitSet s) {
        try {
            s.flip(-1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void badNextSet(BitSet s) {
        try {
            s.nextSetBit(-1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void badNextClear(BitSet s) {
        try {
            s.nextClearBit(-1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void badSetRange(BitSet s) {
        try {
            s.set(3, 2);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void badSetRangeValue(BitSet s) {
        try {
            s.set(-1, 2, true);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void badClearRange(BitSet s) {
        try {
            s.clear(3, 2);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void badFlipRange(BitSet s) {
        try {
            s.flip(-1, 2);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void andNull(BitSet s, /*@ nullable */ BitSet r) {
        //@ assume r == null;
        try {
            s.and(r);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
