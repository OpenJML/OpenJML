import java.lang.ref.*;
import java.util.*;

public class TestReference {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        enqueue(new WeakReference<String>("a"));
        System.out.println("DONE");
    }

    public static void enqueue(Reference<String> r) {
        boolean a = r.isEnqueued();
        boolean b = r.enqueue();
        /*@ nullable */ String s = r.get();
        Reference.reachabilityFence(r);
        //@ check s == null;
    }
}
