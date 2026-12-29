// #1360: these calls are legal in Java, but the library specs' preconditions excluded them
// (String.equalsIgnoreCase(null), also in the issue, is tested with #1357)
import java.util.*;
import java.util.stream.IntStream;

public class TestJava {
    static void range()         { IntStream.range(5, 3); }
    static void rangeClosed()   { IntStream.rangeClosed(5, 3); }
    static void copySignNaN()   { Math.copySign(1.0, Double.NaN); }
    static void copySignOfNaN() { Math.copySign(Double.NaN, 1.0); }
    static void toStringNull()  { Arrays.toString((int[]) null); }
    static void sortNull()      { new ArrayList<String>().sort(null); }
    static void frequencyNull() { Collections.frequency(new ArrayList<String>(), null); }
    static void treeSetNull()   { new TreeSet<String>((Comparator<String>) null); }
    static void control()       { new HashMap<String,String>().get(null); }

    // Not in the issue, but with the same problem
    static void hashCodeNull()  { Arrays.hashCode((int[]) null); }
    static void deepToStringNull() { Arrays.deepToString(null); }
    static void collectionsSortNull() { Collections.sort(new ArrayList<String>(), null); }
    static void treeMapNull()   { new TreeMap<String,String>((Comparator<String>) null); }
}
