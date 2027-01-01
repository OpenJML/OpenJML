import java.util.*;

public class TestBitSetMore {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        ofLongs(new long[]{5, 0});
        ofBytes(new byte[]{5, 0});
        previous(BitSet.valueOf(new long[]{5}));
        previousClear(BitSet.valueOf(new long[]{5}));
        previousNone();
        previousBad(new BitSet(), -2);
        arrays(BitSet.valueOf(new long[]{5}));
        ofNull(null);
        System.out.println("DONE");
    }

    public static void ofLongs(long[] a) {
        //@ assume a.length < 1000;
        BitSet s = BitSet.valueOf(a);
        int n = s.length();
        //@ check n <= 64 * a.length;
    }

    public static void ofBytes(byte[] a) {
        //@ assume a.length < 1000;
        BitSet s = BitSet.valueOf(a);
        int n = s.length();
        //@ check n <= 8 * a.length;
    }

    public static void previous(BitSet s) {
        int i = s.previousSetBit(10);
        boolean a = i >= 0 && s.get(i);
        boolean b = s.get(10);
        //@ check i <= 10 && (i >= 0 ==> a) && (b ==> i == 10);
    }

    public static void previousClear(BitSet s) {
        int i = s.previousClearBit(10);
        boolean a = i >= 0 && s.get(i);
        //@ check i <= 10 && !a;
    }

    public static void previousNone() {
        BitSet s = new BitSet();
        int i = s.previousSetBit(5);
        int j = s.previousClearBit(5);
        //@ check i == -1 && j == 5;
    }

    public static void previousBad(BitSet s, int n) {
        //@ assume n < -1;
        try {
            s.previousSetBit(n);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void arrays(BitSet s) {
        byte[] a = s.toByteArray();
        long[] b = s.toLongArray();
        //@ check a.length <= 8 * b.length && (s.isEmpty() ==> a.length == 0);
    }

    public static void ofNull(long /*@ nullable */ [] a) {
        //@ assume a == null;
        try {
            BitSet.valueOf(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
