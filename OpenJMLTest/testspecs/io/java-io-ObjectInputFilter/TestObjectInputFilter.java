import java.io.*;

public class TestObjectInputFilter {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        merge(ObjectInputFilter.allowFilter(c -> c == String.class, ObjectInputFilter.Status.UNDECIDED));
        wrong_merge_1(ObjectInputFilter.allowFilter(c -> c == String.class, ObjectInputFilter.Status.UNDECIDED));
        wrong_merge_2(ObjectInputFilter.allowFilter(c -> c == String.class, ObjectInputFilter.Status.UNDECIDED));
        System.out.println("DONE");
    }

    public static void merge(ObjectInputFilter f) {
        ObjectInputFilter g = ObjectInputFilter.merge(f, null);
        //@ check g == f;
        /*@ nullable */ ObjectInputFilter h = ObjectInputFilter.Config.createFilter("");
        //@ check h == null;
    }

    public static void wrong_merge_1(ObjectInputFilter f) {
        ObjectInputFilter g = ObjectInputFilter.merge(f, null);
        //@ check g != f;
    }

    public static void wrong_merge_2(ObjectInputFilter f) {
        ObjectInputFilter g = ObjectInputFilter.merge(f, null);
        /*@ nullable */ ObjectInputFilter h = ObjectInputFilter.Config.createFilter("");
        //@ check h != null;
    }
}
