import java.io.*;

public class TestObjectInputFilter {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        merge(ObjectInputFilter.allowFilter(c -> c == String.class, ObjectInputFilter.Status.UNDECIDED));
        wrong_merge_1(ObjectInputFilter.allowFilter(c -> c == String.class, ObjectInputFilter.Status.UNDECIDED));
        wrong_merge_2(ObjectInputFilter.allowFilter(c -> c == String.class, ObjectInputFilter.Status.UNDECIDED));
        info(new Info());
        wrong_info_1(new Info());
        wrong_info_2(new Info());
        wrong_info_3(new Info());
        wrong_info_4(new Info());
        filters(ObjectInputFilter.allowFilter(c -> c == String.class, ObjectInputFilter.Status.UNDECIDED), new Info());
        wrong_filters_1(ObjectInputFilter.allowFilter(c -> c == String.class, ObjectInputFilter.Status.UNDECIDED), new Info());
        wrong_filters_2(ObjectInputFilter.allowFilter(c -> c == String.class, ObjectInputFilter.Status.UNDECIDED), new Info());
        wrong_filters_3(ObjectInputFilter.allowFilter(c -> c == String.class, ObjectInputFilter.Status.UNDECIDED), new Info());
        statuses("ALLOWED");
        wrong_statuses_1("ALLOWED");
        wrong_statuses_2("ALLOWED");
        config();
        wrong_config();
        System.out.println("DONE");
    }

    static class Info implements ObjectInputFilter.FilterInfo {
        public Info() { }
        public /*@ nullable */ Class<?> serialClass() { return null; }
        public long arrayLength() { return -1; }
        public long depth() { return 1; }
        public long references() { return 0; }
        public long streamBytes() { return 0; }
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() {
        setConfig(null, null);
        wrong_setConfig(null, null);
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

    public static void info(ObjectInputFilter.FilterInfo i) {
        /*@ nullable */ Class<?> c = i.serialClass();
        long a = i.arrayLength(), d = i.depth(), r = i.references(), s = i.streamBytes();
        //@ check a >= -1;
        //@ check d >= 1;
        //@ check r >= 0;
        //@ check s >= 0;
    }

    public static void filters(ObjectInputFilter f, ObjectInputFilter.FilterInfo i) {
        ObjectInputFilter g = ObjectInputFilter.rejectFilter(c -> c == String.class, ObjectInputFilter.Status.ALLOWED);
        //@ check g != f;
        ObjectInputFilter h = ObjectInputFilter.rejectUndecidedClass(f);
        //@ check h != f;
        ObjectInputFilter.Status s = f.checkInput(i);
        //@ check s != null;
    }

    public static void statuses(String n) {
        ObjectInputFilter.Status[] a = ObjectInputFilter.Status.values();
        //@ check a.length == 3;
        ObjectInputFilter.Status s = ObjectInputFilter.Status.valueOf(n);
        //@ check s != null;
    }

    public static void config() {
        /*@ nullable */ ObjectInputFilter f = ObjectInputFilter.Config.getSerialFilter();
        java.util.function.BinaryOperator<ObjectInputFilter> o = ObjectInputFilter.Config.getSerialFilterFactory();
        //@ check o != null;
    }

    public static void setConfig(ObjectInputFilter f, java.util.function.BinaryOperator<ObjectInputFilter> o) {
        ObjectInputFilter.Config.setSerialFilter(f);
        ObjectInputFilter.Config.setSerialFilterFactory(o);
        //@ check f != null;
    }

    public static void wrong_info_1(ObjectInputFilter.FilterInfo i) {
        /*@ nullable */ Class<?> c = i.serialClass();
        long a = i.arrayLength(), d = i.depth(), r = i.references(), s = i.streamBytes();
        //@ check !(a >= -1);
    }

    public static void wrong_info_2(ObjectInputFilter.FilterInfo i) {
        /*@ nullable */ Class<?> c = i.serialClass();
        long a = i.arrayLength(), d = i.depth(), r = i.references(), s = i.streamBytes();
        //@ check !(d >= 1);
    }

    public static void wrong_info_3(ObjectInputFilter.FilterInfo i) {
        /*@ nullable */ Class<?> c = i.serialClass();
        long a = i.arrayLength(), d = i.depth(), r = i.references(), s = i.streamBytes();
        //@ check !(r >= 0);
    }

    public static void wrong_info_4(ObjectInputFilter.FilterInfo i) {
        /*@ nullable */ Class<?> c = i.serialClass();
        long a = i.arrayLength(), d = i.depth(), r = i.references(), s = i.streamBytes();
        //@ check !(s >= 0);
    }

    public static void wrong_filters_1(ObjectInputFilter f, ObjectInputFilter.FilterInfo i) {
        ObjectInputFilter g = ObjectInputFilter.rejectFilter(c -> c == String.class, ObjectInputFilter.Status.ALLOWED);
        //@ check g == f;
    }

    public static void wrong_filters_2(ObjectInputFilter f, ObjectInputFilter.FilterInfo i) {
        ObjectInputFilter g = ObjectInputFilter.rejectFilter(c -> c == String.class, ObjectInputFilter.Status.ALLOWED);
        ObjectInputFilter h = ObjectInputFilter.rejectUndecidedClass(f);
        //@ check h == f;
    }

    public static void wrong_filters_3(ObjectInputFilter f, ObjectInputFilter.FilterInfo i) {
        ObjectInputFilter g = ObjectInputFilter.rejectFilter(c -> c == String.class, ObjectInputFilter.Status.ALLOWED);
        ObjectInputFilter h = ObjectInputFilter.rejectUndecidedClass(f);
        ObjectInputFilter.Status s = f.checkInput(i);
        //@ check s == null;
    }

    public static void wrong_statuses_1(String n) {
        ObjectInputFilter.Status[] a = ObjectInputFilter.Status.values();
        //@ check a.length != 3;
    }

    public static void wrong_statuses_2(String n) {
        ObjectInputFilter.Status[] a = ObjectInputFilter.Status.values();
        ObjectInputFilter.Status s = ObjectInputFilter.Status.valueOf(n);
        //@ check s == null;
    }

    public static void wrong_config() {
        /*@ nullable */ ObjectInputFilter f = ObjectInputFilter.Config.getSerialFilter();
        java.util.function.BinaryOperator<ObjectInputFilter> o = ObjectInputFilter.Config.getSerialFilterFactory();
        //@ check o == null;
    }

    public static void wrong_setConfig(ObjectInputFilter f, java.util.function.BinaryOperator<ObjectInputFilter> o) {
        ObjectInputFilter.Config.setSerialFilter(f);
        ObjectInputFilter.Config.setSerialFilterFactory(o);
        //@ check f == null;
    }
}
