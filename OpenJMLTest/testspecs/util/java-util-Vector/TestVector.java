import java.util.Vector;

// Queries accept a null argument (#1340). Vector's mutator specs are infeasible and elementCount is not linked to
// values, so little more can be checked yet
public class TestVector {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        nulls();
        wrong_nulls();
    }

    public static void nulls() {
        Vector<Integer> a = new Vector<Integer>();
        boolean b = a.contains(null);
        //@ check b == a.contains(null);
        int k = a.indexOf(null);
        //@ check k >= -1;
    }

    public static void wrong_nulls() {
        Vector<Integer> a = new Vector<Integer>();
        boolean b = a.contains(null);
        //@ check !(b == a.contains(null));
        int k = a.indexOf(null);
        //@ check !(k >= -1);
    }
}
