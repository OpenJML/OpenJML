import org.jmlspecs.annotation.Nullable;
import java.util.ArrayList;
import java.util.List;

// A collection whose type argument is @Nullable holds null (#1340)
public class TestList {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        nulls();
        wrong_nulls_1();
        wrong_nulls_2();
        wrong_nulls_3();
        wrong_nulls_4();
        wrong_nulls_5();
        sortNull();
        wrong_sortNull();
        removeAbsent();
        wrong_removeAbsent();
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

    public static void wrong_nulls_1() {
        List<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        //@ check !(b);
    }

    public static void wrong_nulls_2() {
        List<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        @Nullable Integer old = a.set(0, null);
        //@ check !(old == null);
    }

    public static void wrong_nulls_3() {
        List<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        @Nullable Integer old = a.set(0, null);
        int k = a.lastIndexOf(null);
        //@ check !(k == 0);
    }

    public static void wrong_nulls_4() {
        List<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        @Nullable Integer old = a.set(0, null);
        int k = a.lastIndexOf(null);
        b = a.remove(null);
        //@ check !(b);
    }

    public static void wrong_nulls_5() {
        List<@Nullable Integer> a = new ArrayList<@Nullable Integer>();
        boolean b = a.add(null);
        @Nullable Integer old = a.set(0, null);
        int k = a.lastIndexOf(null);
        b = a.remove(null);
        //@ check !(a.size() == 0);
    }

    public static void sortNull() {
        List<String> a = new ArrayList<String>();
        a.add("b");
        a.sort(null);
        //@ check a.size() == 1;
    }

    public static void wrong_sortNull() {
        List<String> a = new ArrayList<String>();
        a.add("b");
        a.sort(null);
        //@ check a.size() == 0;
    }

    public static void removeAbsent() {
        List<Integer> a = new ArrayList<Integer>();
        boolean b = a.remove(Integer.valueOf(1));
        //@ check !b;
    }

    public static void wrong_removeAbsent() {
        List<Integer> a = new ArrayList<Integer>();
        boolean b = a.remove(Integer.valueOf(1));
        //@ check !(!b);
    }
}
