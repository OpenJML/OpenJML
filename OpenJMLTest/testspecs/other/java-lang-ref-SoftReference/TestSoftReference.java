import java.lang.ref.*;
import java.util.*;

public class TestSoftReference {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create("a", new ReferenceQueue<String>());
        clear(new SoftReference<String>("a"));
        refers();
        System.out.println("DONE");
    }

    public static void create(String s, ReferenceQueue<String> q) {
        SoftReference<String> r = new SoftReference<String>(s);
        SoftReference<String> p = new SoftReference<String>(s, q);
        /*@ nullable */ String a = r.get();
        boolean b = a == null || a == s;
        //-RAC@ check b;
        //@ check r != p;
    }

    public static void clear(SoftReference<String> r) {
        r.clear();
        /*@ nullable */ String a = r.get();
        //@ check a == null;
    }

    public static void refers() {
        SoftReference<String> r = new SoftReference<String>(null);
        boolean a = r.refersTo(null);
        //-RAC@ check a;
        boolean b = r.refersTo("x");
        //-RAC@ check !b;
    }
}
