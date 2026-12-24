import org.jmlspecs.annotation.Nullable;
import java.util.ArrayList;
import java.util.Collection;

// A collection whose type argument is @Nullable holds null (#1340)
public class TestCollection {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        nulls();
        wrong_nulls();
    }

    public static void nulls() {
        Collection<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        //@ check b;
        b = a.contains(null);
        //@ check b;
        b = a.remove(null);
        //@ check b;
        //@ check a.size() == 0;
    }

    public static void wrong_nulls() {
        Collection<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        //@ check !(b);
        b = a.contains(null);
        //@ check !(b);
        b = a.remove(null);
        //@ check !(b);
        //@ check !(a.size() == 0);
    }
}
