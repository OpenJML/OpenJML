import java.util.concurrent.*;
import java.util.*;

public class TestCopyOnWriteArrayList {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        ofList(List.of("a", "b"));
        ofArray(new String[]{"a", "b"});
        add("a", "b");
        addAt(new CopyOnWriteArrayList<String>(List.of("a", "b")), "c");
        set(new CopyOnWriteArrayList<String>(List.of("a", "b")), "c");
        addIfAbsent(new CopyOnWriteArrayList<String>(List.of("a", "b")), "c");
        addIfPresent(new CopyOnWriteArrayList<String>(List.of("a", "b")), "a");
        addAllAbsent(new CopyOnWriteArrayList<String>(List.of("a", "b")), List.of("a", "c"));
        indexFrom(new CopyOnWriteArrayList<String>(List.of("a", "b")), "a");
        ends(new CopyOnWriteArrayList<String>(List.of("a", "b")));
        copy(new CopyOnWriteArrayList<String>(List.of("a", "b")));
        clear(new CopyOnWriteArrayList<String>(List.of("a", "b")));
        getBad(new CopyOnWriteArrayList<String>(List.of("a", "b")), -1);
        indexBad(new CopyOnWriteArrayList<String>(List.of("a", "b")), -1);
        lastIndexBad(new CopyOnWriteArrayList<String>(List.of("a", "b")), 9);
        getFirstOfEmpty();
        nullArray(null);
        nullCollection(null);
        addAllAbsentNull(null);
        System.out.println("DONE");
    }

    public static void empty() {
        CopyOnWriteArrayList<String> s = new CopyOnWriteArrayList<String>();
        boolean b = s.isEmpty();
        //@ check b && s.size() == 0;
    }

    public static void ofList(List<String> c) {
        CopyOnWriteArrayList<String> s = new CopyOnWriteArrayList<String>(c);
        //@ check s.size() == c.size();
        if (c.size() > 0) {
            /*@ nullable */ String a = s.get(0);
            //@ check a == c.get(0);
        }
    }

    public static void ofArray(String[] c) {
        //@ assume c.length > 1;
        CopyOnWriteArrayList<String> s = new CopyOnWriteArrayList<String>(c);
        String a = s.get(1);
        //@ check s.size() == c.length && a == c[1];
    }

    public static void add(String a, String b) {
        CopyOnWriteArrayList<String> s = new CopyOnWriteArrayList<String>();
        s.add(a);
        s.add(b);
        String x = s.get(0);
        String y = s.get(1);
        //@ check x == a && y == b && s.size() == 2;
    }

    public static void addAt(CopyOnWriteArrayList<String> s, String a) {
        //@ assume s.size() == 2;
        s.add(1, a);
        String x = s.get(1);
        //@ check x == a && s.size() == 3;
    }

    public static void set(CopyOnWriteArrayList<String> s, String a) {
        //@ assume s.size() == 2;
        /*@ nullable */ String x = s.get(1);
        /*@ nullable */ String y = s.set(1, a);
        /*@ nullable */ String z = s.get(1);
        //@ check x == y && z == a && s.size() == 2;
    }

    public static void addIfAbsent(CopyOnWriteArrayList<String> s, String a) {
        //@ assume !s.contains(a);
        int n = s.size();
        boolean b = s.addIfAbsent(a);
        String x = s.get(n);
        //@ check b && x == a && s.size() == n + 1;
    }

    public static void addIfPresent(CopyOnWriteArrayList<String> s, String a) {
        //@ assume s.contains(a);
        int n = s.size();
        boolean b = s.addIfAbsent(a);
        //@ check !b && s.size() == n;
    }

    public static void addAllAbsent(CopyOnWriteArrayList<String> s, List<String> c) {
        int n = s.size();
        int k = s.addAllAbsent(c);
        //@ check s.size() == n + k && k <= \old(c.size());
    }

    public static void indexFrom(CopyOnWriteArrayList<String> s, String a) {
        int i = s.indexOf(a, 1);
        int j = s.lastIndexOf(a, -1);
        //@ check (i == -1 || i >= 1) && j == -1;
    }

    public static void ends(CopyOnWriteArrayList<String> s) {
        //@ assume s.size() == 2;
        String a = s.getFirst();
        String b = s.getLast();
        String c = s.removeFirst();
        String d = s.removeLast();
        //@ check a == c && b == d && s.isEmpty();
    }

    public static void copy(CopyOnWriteArrayList<String> s) {
        Object x = s.clone();
        //@ check x instanceof CopyOnWriteArrayList && ((CopyOnWriteArrayList<?>) x).size() == s.size();
    }

    public static void clear(CopyOnWriteArrayList<String> s) {
        s.clear();
        boolean b = s.isEmpty();
        //@ check b;
    }

    public static void getBad(CopyOnWriteArrayList<String> s, int i) {
        //@ assume i < 0;
        try {
            s.get(i);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void indexBad(CopyOnWriteArrayList<String> s, int i) {
        //@ assume i < 0;
        try {
            s.indexOf("a", i);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void lastIndexBad(CopyOnWriteArrayList<String> s, int i) {
        //@ assume i >= s.size();
        try {
            s.lastIndexOf("a", i);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void getFirstOfEmpty() {
        CopyOnWriteArrayList<String> s = new CopyOnWriteArrayList<String>();
        try {
            s.getFirst();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void nullArray(String /*@ nullable */ [] c) {
        //@ assume c == null;
        try {
            new CopyOnWriteArrayList<String>(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullCollection(/*@ nullable */ Collection<String> c) {
        //@ assume c == null;
        try {
            new CopyOnWriteArrayList<String>(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void addAllAbsentNull(/*@ nullable */ Collection<String> c) {
        CopyOnWriteArrayList<String> s = new CopyOnWriteArrayList<String>();
        //@ assume c == null;
        try {
            s.addAllAbsent(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
