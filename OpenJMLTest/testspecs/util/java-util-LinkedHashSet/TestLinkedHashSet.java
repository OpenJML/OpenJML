import java.util.*;

public class TestLinkedHashSet {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        capacity(3);
        badCapacity(-1);
        badCapacity2(-1);
        badNumber(-1);
        badLoad(0f);
        nullCollection(null);
        ofSet(new LinkedHashSet<String>());
        ofList(List.of("a", "a", "b"));
        addFirst("a");
        addLast(new LinkedHashSet<String>(List.of("a", "b")), "c");
        ends(new LinkedHashSet<String>(List.of("a", "b")));
        reversed(new LinkedHashSet<String>(List.of("a", "b")));
        getFirstOfEmpty();
        getLastOfEmpty();
        removeFirstOfEmpty();
        removeLastOfEmpty();
        System.out.println("DONE");
    }

    public static void empty() {
        LinkedHashSet<String> s = new LinkedHashSet<String>();
        boolean b = s.isEmpty();
        //@ check b && s.size() == 0;
    }

    public static void capacity(int n) {
        //@ assume 0 <= n < 1000;
        LinkedHashSet<String> s = new LinkedHashSet<String>(n);
        LinkedHashSet<String> r = new LinkedHashSet<String>(n, 0.5f);
        LinkedHashSet<String> u = LinkedHashSet.newLinkedHashSet(n);
        boolean b = s.isEmpty() && r.isEmpty() && u.isEmpty();
        //@ check b;
    }

    public static void badCapacity(int n) {
        //@ assume n < 0;
        try {
            new LinkedHashSet<String>(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badCapacity2(int n) {
        //@ assume n < 0;
        try {
            new LinkedHashSet<String>(n, 0.5f);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badNumber(int n) {
        //@ assume n < 0;
        try {
            LinkedHashSet.newLinkedHashSet(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badLoad(float f) {
        //@ assume f == 0;
        try {
            new LinkedHashSet<String>(3, f);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullCollection(/*@ nullable */ Collection<String> c) {
        //@ assume c == null;
        try {
            new LinkedHashSet<String>(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofSet(LinkedHashSet<String> s) {
        LinkedHashSet<String> r = new LinkedHashSet<String>(s);
        //@ check r.size() == s.size();
    }

    public static void ofList(List<String> c) {
        LinkedHashSet<String> s = new LinkedHashSet<String>(c);
        //@ check s.size() <= c.size();
    }

    public static void addFirst(String a) {
        LinkedHashSet<String> s = new LinkedHashSet<String>();
        s.addFirst(a);
        int n = s.size();
        boolean b = s.contains(a);
        //@ check n == 1 && b;
    }

    public static void addLast(LinkedHashSet<String> s, String a) {
        //@ assume !s.contains(a);
        int n = s.size();
        s.addLast(a);
        String b = s.getLast();
        //@ check b == a && s.size() == n + 1;
    }

    public static void ends(LinkedHashSet<String> s) {
        //@ assume s.size() == 2;
        String a = s.getFirst();
        String b = s.getLast();
        String c = s.removeFirst();
        String d = s.removeLast();
        //@ check a == c && b == d && s.isEmpty();
    }

    public static void reversed(LinkedHashSet<String> s) {
        //@ assume !s.isEmpty();
        String a = s.getLast();
        int n = s.reversed().size();
        String b = s.reversed().getFirst();
        //@ check a == b && n == s.size();
    }

    public static void getFirstOfEmpty() {
        LinkedHashSet<String> s = new LinkedHashSet<String>();
        try {
            s.getFirst();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void getLastOfEmpty() {
        LinkedHashSet<String> s = new LinkedHashSet<String>();
        try {
            s.getLast();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void removeFirstOfEmpty() {
        LinkedHashSet<String> s = new LinkedHashSet<String>();
        try {
            s.removeFirst();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void removeLastOfEmpty() {
        LinkedHashSet<String> s = new LinkedHashSet<String>();
        try {
            s.removeLast();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }
}
