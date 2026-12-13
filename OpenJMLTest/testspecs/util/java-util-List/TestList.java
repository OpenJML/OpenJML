import org.jmlspecs.annotation.Nullable;
import java.util.ArrayList;
import java.util.List;

// A collection whose type argument is @Nullable holds null (#1340)
public class TestList {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        nulls();
        wrong_nulls();
    }

    public static void nulls() {
        List<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        //@ check b;
        @Nullable Integer old = a.set(0, null);
        //@ check old == null;
        int k = a.lastIndexOf(null);
        //@ check k == 0;
        b = a.remove(null);
        //@ check b;
        //@ check a.size() == 0;
    }

    public static void wrong_nulls() {
        List<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        //@ check !(b);
        @Nullable Integer old = a.set(0, null);
        //@ check !(old == null);
        int k = a.lastIndexOf(null);
        //@ check !(k == 0);
        b = a.remove(null);
        //@ check !(b);
        //@ check !(a.size() == 0);
    }
}
