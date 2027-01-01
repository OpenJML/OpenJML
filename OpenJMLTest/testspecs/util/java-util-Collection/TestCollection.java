import org.jmlspecs.annotation.Nullable;
import java.util.ArrayList;
import java.util.Collection;
import java.util.*;
import java.util.function.IntFunction;

// A collection whose type argument is @Nullable holds null (#1340)
public class TestCollection {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        nulls();
        wrong_nulls_1();
        wrong_nulls_2();
        wrong_nulls_3();
        wrong_nulls_4();
        toArrayNullGenerator(List.of("a"), null);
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

    public static void wrong_nulls_1() {
        Collection<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        //@ check !(b);
    }

    public static void wrong_nulls_2() {
        Collection<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        b = a.contains(null);
        //@ check !(b);
    }

    public static void wrong_nulls_3() {
        Collection<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        b = a.contains(null);
        b = a.remove(null);
        //@ check !(b);
    }

    public static void wrong_nulls_4() {
        Collection<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        b = a.contains(null);
        b = a.remove(null);
        //@ check !(a.size() == 0);
    }

    public static void toArrayNullGenerator(Collection<String> c, /*@ nullable */ IntFunction<String[]> f) {
        //@ assume f == null;
        try {
            c.toArray(f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
