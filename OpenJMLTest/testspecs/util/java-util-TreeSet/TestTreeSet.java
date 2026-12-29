import java.util.Comparator;
import java.util.TreeSet;

/** Tests of the TreeSet(Comparator) constructor with a null comparator (#1360); other methods are not yet covered.
    Each wrong_ method has one claim that is false. */
public class TestTreeSet {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        wrong_null();
        System.out.println("END");
    }

    public static void empty() {
        TreeSet<String> s = new TreeSet<String>((Comparator<String>) null);
        //@ check s != null;
    }

    public static void wrong_null() {
        TreeSet<String> s = new TreeSet<String>((Comparator<String>) null);
        //@ check s == null;
    }
}
