import java.util.BitSet;

// Tests the constructors of BitSet (#1358).
// Each wrong_ method makes one false claim, which must be reported.
public class TestBitSet {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        sized();
        sizedZero();
        negativeSize();
        wrong_negativeSize();
        wrong_sized();
        System.out.println("DONE");
    }

    public static void empty() {
        BitSet b = new BitSet();
        int n = b.cardinality();
        //@ check n == 0;
    }

    public static void sized() {
        BitSet b = new BitSet(10);
        int n = b.cardinality();
        int s = b.size();
        //@ check n == 0;
        //@ check s >= 10;
    }

    public static void sizedZero() {
        BitSet b = new BitSet(0);
        int n = b.cardinality();
        //@ check n == 0;
    }

    public static void negativeSize() {
        try {
            new BitSet(-1);
            //@ unreachable;
        } catch (NegativeArraySizeException e) {
        }
    }

    public static void wrong_negativeSize() {
        boolean threw = false;
        try {
            new BitSet(-1);
        } catch (NegativeArraySizeException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_sized() {
        BitSet b = new BitSet(10);
        int n = b.cardinality();
        //@ check n != 0;
    }
}
