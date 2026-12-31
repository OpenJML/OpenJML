import java.text.*;

public class TestCollationKey {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        source("x");
        wrong_source_1("x");
        wrong_source_2("x");
        wrong_source_3("x");
        System.out.println("DONE");
    }

    static class Sub extends CollationKey {
        //@ public normal_behavior
        //-RAC@   ensures this.source == source;
        //@ pure
        public Sub(String source) { super(source); }
        //@ skipesc
        //@ pure
        public int compareTo(/*@ nullable */ CollationKey k) { return getSourceString().compareTo(k.getSourceString()); }
        //@ pure
        public byte[] toByteArray() { return new byte[1]; }
    }

    public static void source(String s) {
        CollationKey k = new Sub(s);
        //@ check k.getSourceString() == s;
        byte[] b = k.toByteArray();
        //@ check b != null;
        int c = k.compareTo(k);
        //@ check c == 0;
    }

    public static void wrong_source_1(String s) {
        CollationKey k = new Sub(s);
        //@ check k.getSourceString() != s;
    }

    public static void wrong_source_2(String s) {
        CollationKey k = new Sub(s);
        byte[] b = k.toByteArray();
        //@ check b == null;
    }

    public static void wrong_source_3(String s) {
        CollationKey k = new Sub(s);
        byte[] b = k.toByteArray();
        int c = k.compareTo(k);
        //@ check c != 0;
    }
}
