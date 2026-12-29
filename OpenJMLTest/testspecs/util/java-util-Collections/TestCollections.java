import java.util.ArrayList;
import java.util.Collections;
import java.util.List;

/** Tests of Collections.sort(List,Comparator) and frequency (#1360); other methods are not yet covered.
    Each wrong_ method has one claim that is false. */
public class TestCollections {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        sort();
        wrong_sort();
        frequency();
        wrong_frequency();
        frequencyEmpty();
        wrong_frequencyEmpty();
        System.out.println("END");
    }

    public static void sort() {
        List<String> a = new ArrayList<String>();
        a.add("b");
        Collections.sort(a, null);
        //@ check a.size() == 1;
    }

    public static void wrong_sort() {
        List<String> a = new ArrayList<String>();
        a.add("b");
        Collections.sort(a, null);
        //@ check a.size() == 0;
    }

    public static void frequency() {
        List<String> a = new ArrayList<String>();
        a.add("b");
        int n = Collections.frequency(a, null);
        //@ check 0 <= n && n <= 1;
    }

    public static void wrong_frequency() {
        List<String> a = new ArrayList<String>();
        a.add("b");
        int n = Collections.frequency(a, null);
        //@ check n > 0;
    }

    public static void frequencyEmpty() {
        List<String> a = new ArrayList<String>();
        int n = Collections.frequency(a, "b");
        //@ check n == 0;
    }

    public static void wrong_frequencyEmpty() {
        List<String> a = new ArrayList<String>();
        int n = Collections.frequency(a, "b");
        //@ check n != 0;
    }
}
