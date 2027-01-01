import java.lang.ref.*;
import java.util.*;

public class TestReferenceQueue {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        poll(new ReferenceQueue<String>());
        remove(new ReferenceQueue<String>());
        badTime(new ReferenceQueue<String>());
        System.out.println("DONE");
    }

    public static void poll(ReferenceQueue<String> q) {
        ReferenceQueue<String> p = new ReferenceQueue<String>();
        /*@ nullable */ Object a = q.poll();
        //@ check p != q;
    }

    public static void remove(ReferenceQueue<String> q) {
        try {
            /*@ nullable */ Object a = q.remove(1);
            boolean b = a == null || a != null;
            //@ check b;
        } catch (InterruptedException e) {
        }
    }

    public static void badTime(ReferenceQueue<String> q) {
        try {
            q.remove(-1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        } catch (InterruptedException e) {
        }
    }
}
