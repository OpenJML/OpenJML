import java.nio.file.attribute.*;

public class TestFileAttribute {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        get("x");
        wrong_value(new Attr("x"));
        name(new Attr("x"));
        wrong_name(new Attr("x"));
        System.out.println("DONE");
    }

    static class Attr implements FileAttribute<String> {
        private /*@ spec_public */ final String v;
        //@ public normal_behavior
        //@   ensures v == s;
        //@ pure
        public Attr(String s) { v = s; }
        //@ also public normal_behavior
        //@   ensures \result.equals("n");
        //@ spec_pure
        public String name() { return "n"; }
        //@ also public normal_behavior
        //@   ensures \result == v;
        //@ spec_pure
        public String value() { return v; }
    }

    public static void get(String s) {
        Attr a = new Attr(s);
        String n = a.name(), v = a.value();
        //@ check n.equals("n") & v == s;
    }

    public static void wrong_value(FileAttribute<String> a) {
        String v = a.value();
        //@ check v.equals("y");
    }

    public static void name(FileAttribute<String> a) {
        String n = a.name();
        //@ check n != null;
    }

    public static void wrong_name(FileAttribute<String> a) {
        String n = a.name();
        //@ check n.length() == 0;
    }
}
