import java.lang.ref.*;
import java.util.*;

public class TestPhantomReference {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        get("a", new ReferenceQueue<String>());
        System.out.println("DONE");
    }

    public static void get(String s, ReferenceQueue<String> q) {
        PhantomReference<String> r = new PhantomReference<String>(s, q);
        /*@ nullable */ String a = r.get();
        boolean b = r.refersTo(s);
        //@ check a == null;
    }
}
