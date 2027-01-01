import java.lang.ref.*;
import java.util.*;

public class TestWeakReference {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create("a", new ReferenceQueue<String>());
        clear(new WeakReference<String>("a"));
        refers();
        System.out.println("DONE");
    }

    public static void create(String s, ReferenceQueue<String> q) {
        WeakReference<String> r = new WeakReference<String>(s);
        WeakReference<String> p = new WeakReference<String>(s, q);
        /*@ nullable */ String a = r.get();
        boolean b = a == null || a == s;
        //-RAC@ check b;
        //@ check r != p;
    }

    public static void clear(WeakReference<String> r) {
        r.clear();
        /*@ nullable */ String a = r.get();
        //@ check a == null;
    }

    public static void refers() {
        WeakReference<String> r = new WeakReference<String>(null);
        boolean a = r.refersTo(null);
        //-RAC@ check a;
        boolean b = r.refersTo("x");
        //-RAC@ check !b;
    }
}
