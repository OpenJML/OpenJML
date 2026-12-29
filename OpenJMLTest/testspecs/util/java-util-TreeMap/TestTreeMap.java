import java.util.Comparator;
import java.util.Map;
import java.util.SortedMap;
import java.util.TreeMap;

/** Tests of the TreeMap constructors (#1360); the .jml does not yet declare the other methods.
    Each wrong_ method has one claim that is false. */
public class TestTreeMap {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        noArgs();
        wrong_noArgs();
        nullComparator();
        wrong_nullComparator();
        fromMap(new TreeMap<String,String>());
        wrong_fromMap(new TreeMap<String,String>());
        fromSortedMap(new TreeMap<String,String>());
        wrong_fromSortedMap(new TreeMap<String,String>());
        System.out.println("END");
    }

    public static void noArgs() {
        TreeMap<String,String> t = new TreeMap<String,String>();
        //@ check t.size() == 0;
    }

    public static void wrong_noArgs() {
        TreeMap<String,String> t = new TreeMap<String,String>();
        //@ check t.size() != 0;
    }

    public static void nullComparator() {
        TreeMap<String,String> t = new TreeMap<String,String>((Comparator<String>) null);
        //@ check t.size() == 0;
    }

    public static void wrong_nullComparator() {
        TreeMap<String,String> t = new TreeMap<String,String>((Comparator<String>) null);
        //@ check t.size() != 0;
    }

    public static void fromMap(Map<String,String> m) {
        TreeMap<String,String> t = new TreeMap<String,String>(m);
        //@ check t.size() <= m.size();
    }

    public static void wrong_fromMap(Map<String,String> m) {
        TreeMap<String,String> t = new TreeMap<String,String>(m);
        //@ check t.size() < m.size();
    }

    public static void fromSortedMap(SortedMap<String,String> m) {
        TreeMap<String,String> t = new TreeMap<String,String>(m);
        //@ check t.size() == m.size();
    }

    public static void wrong_fromSortedMap(SortedMap<String,String> m) {
        TreeMap<String,String> t = new TreeMap<String,String>(m);
        //@ check t.size() != m.size();
    }
}
