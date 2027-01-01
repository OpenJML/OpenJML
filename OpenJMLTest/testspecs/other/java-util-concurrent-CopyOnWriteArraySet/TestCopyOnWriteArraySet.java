import java.util.concurrent.*;
import java.util.*;

public class TestCopyOnWriteArraySet {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        add("a");
        remove(new CopyOnWriteArraySet<String>(List.of("a", "b")), "a");
        ofList(List.of("a", "a", "b"));
        clear(new CopyOnWriteArraySet<String>(List.of("a", "b")));
        toArray(new CopyOnWriteArraySet<String>(List.of("a", "b")));
        removeIf(new CopyOnWriteArraySet<String>(List.of("a", "b")));
        nullCollection(null);
        System.out.println("DONE");
    }

    public static void empty() {
        CopyOnWriteArraySet<String> s = new CopyOnWriteArraySet<String>();
        boolean b = s.isEmpty();
        //@ check b && s.size() == 0;
    }

    public static void add(String a) {
        CopyOnWriteArraySet<String> s = new CopyOnWriteArraySet<String>();
        boolean b = s.add(a);
        int n = s.size();
        //@ check b ==> n == 1;
    }

    public static void remove(CopyOnWriteArraySet<String> s, String a) {
        //@ assume s.contains(a);
        boolean b = s.remove(a);
        boolean c = s.contains(a);
        //@ check b && !c;
    }

    public static void ofList(List<String> c) {
        CopyOnWriteArraySet<String> s = new CopyOnWriteArraySet<String>(c);
        //@ check s.size() <= c.size();
    }

    public static void clear(CopyOnWriteArraySet<String> s) {
        s.clear();
        boolean b = s.isEmpty();
        //@ check b;
    }

    public static void toArray(CopyOnWriteArraySet<String> s) {
        Object[] a = s.toArray();
        //@ check a.length == s.size();
    }

    public static void removeIf(CopyOnWriteArraySet<String> s) {
        int n = s.size();
        boolean b = s.removeIf(x -> x.isEmpty());
        //@ check s.size() <= n;
    }

    public static void nullCollection(/*@ nullable */ Collection<String> c) {
        //@ assume c == null;
        try {
            new CopyOnWriteArraySet<String>(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
