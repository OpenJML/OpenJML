import java.util.*;

public class TestCollectionsViews {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        unmodifiableList(sample());
        unmodifiableSet(new HashSet<String>(List.of("a")), "a");
        unmodifiableMap(new HashMap<String, String>(Map.of("a", "b")), "a");
        unmodifiableSortedSet(new TreeSet<String>(List.of("a", "b")));
        unmodifiableCollectionNull(null);
        unmodifiableSortedMapNull(null);
        unmodifiableNavigableSetNull(null);
        synchronizedList(sample());
        synchronizedSet(new HashSet<String>(List.of("a")), "a");
        synchronizedMap(new HashMap<String, String>(Map.of("a", "b")), "a");
        synchronizedSortedSet(new TreeSet<String>(List.of("a", "b")));
        synchronizedCollectionNull(null);
        synchronizedSortedMapNull(null);
        synchronizedNavigableSetNull(null);
        viewChanges();
        checkedList(sample());
        checkedNull(sample(), null);
        empties();
        emptySorted();
        singletons("a");
        nCopies(3, "a");
        nCopiesNegative();
        enumerations(List.of("a"));
        listOfNone();
        disjoint(List.of("a"));
        addNone(sample());
        setOfMap();
        setOfFullMap(new HashMap<String, Boolean>(Map.of("a", true)));
        lifo(new ArrayDeque<String>(List.of("a", "b")));
        orders();
        constants();
        System.out.println("DONE");
    }

    static List<String> sample() {
        ArrayList<String> s = new ArrayList<String>();
        s.add("a");
        s.add("b");
        s.add("c");
        return s;
    }

    public static void unmodifiableList(List<String> s) {
        //@ assume s.size() == 3;
        List<String> v = Collections.unmodifiableList(s);
        String a = v.get(1);
        String b = s.get(1);
        //@ check v.size() == 3 && a == b;
    }

    public static void unmodifiableSet(Set<String> c, String x) {
        Set<String> v = Collections.unmodifiableSet(c);
        boolean a = v.contains(x);
        boolean b = c.contains(x);
        //@ check a == b && v.size() == c.size();
    }

    public static void unmodifiableMap(Map<String, String> m, String x) {
        Map<String, String> v = Collections.unmodifiableMap(m);
        /*@ nullable */ String a = v.get(x);
        /*@ nullable */ String b = m.get(x);
        //@ check a == b && v.size() == m.size();
    }

    public static void unmodifiableSortedSet(SortedSet<String> c) {
        //@ assume !c.isEmpty();
        SortedSet<String> v = Collections.unmodifiableSortedSet(c);
        String a = v.first();
        String b = c.first();
        //@ check a == b && v.comparator() == c.comparator();
    }

    public static void unmodifiableCollectionNull(/*@ nullable */ Collection<String> c) {
        //@ assume c == null;
        try {
            Collections.unmodifiableCollection(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void unmodifiableSortedMapNull(/*@ nullable */ SortedMap<String, String> c) {
        //@ assume c == null;
        try {
            Collections.unmodifiableSortedMap(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void unmodifiableNavigableSetNull(/*@ nullable */ NavigableSet<String> c) {
        //@ assume c == null;
        try {
            Collections.unmodifiableNavigableSet(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void synchronizedList(List<String> s) {
        //@ assume s.size() == 3;
        List<String> v = Collections.synchronizedList(s);
        String a = v.get(1);
        String b = s.get(1);
        //@ check v.size() == 3 && a == b;
    }

    public static void synchronizedSet(Set<String> c, String x) {
        Set<String> v = Collections.synchronizedSet(c);
        boolean a = v.contains(x);
        boolean b = c.contains(x);
        //@ check a == b && v.size() == c.size();
    }

    public static void synchronizedMap(Map<String, String> m, String x) {
        Map<String, String> v = Collections.synchronizedMap(m);
        /*@ nullable */ String a = v.get(x);
        /*@ nullable */ String b = m.get(x);
        //@ check a == b && v.size() == m.size();
    }

    public static void synchronizedSortedSet(SortedSet<String> c) {
        //@ assume !c.isEmpty();
        SortedSet<String> v = Collections.synchronizedSortedSet(c);
        String a = v.first();
        String b = c.first();
        //@ check a == b && v.comparator() == c.comparator();
    }

    public static void synchronizedCollectionNull(/*@ nullable */ Collection<String> c) {
        //@ assume c == null;
        try {
            Collections.synchronizedCollection(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void synchronizedSortedMapNull(/*@ nullable */ SortedMap<String, String> c) {
        //@ assume c == null;
        try {
            Collections.synchronizedSortedMap(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void synchronizedNavigableSetNull(/*@ nullable */ NavigableSet<String> c) {
        //@ assume c == null;
        try {
            Collections.synchronizedNavigableSet(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void viewChanges() {
        ArrayList<String> s = new ArrayList<String>();
        List<String> v = Collections.unmodifiableList(s);
        s.add("a");
        int n = v.size();
        int m = s.size();
        //@ check m == 1 && n >= 0;
    }

    public static void checkedList(List<String> s) {
        List<String> v = Collections.checkedList(s, String.class);
        //@ check v.size() == s.size();
    }

    public static void checkedNull(List<String> s, /*@ nullable */ Class<String> k) {
        //@ assume k == null;
        try {
            Collections.checkedList(s, k);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void empties() {
        boolean a = Collections.emptySet().isEmpty();
        boolean b = Collections.emptyIterator().hasNext();
        boolean c = Collections.emptyEnumeration().hasMoreElements();
        boolean d = Collections.emptyListIterator().hasNext();
        //@ check a && !b && !c && !d;
    }

    public static void emptySorted() {
        SortedSet<String> s = Collections.emptySortedSet();
        NavigableMap<String, String> m = Collections.emptyNavigableMap();
        //@ check s.isEmpty() && m.isEmpty();
    }

    public static void singletons(String x) {
        Set<String> s = Collections.singleton(x);
        boolean b = s.contains(x);
        Map<String, String> m = Collections.singletonMap(x, "v");
        String v = m.get(x);
        //@ check b && s.size() == 1 && m.size() == 1 && v == "v";
    }

    public static void nCopies(int n, String x) {
        //@ assume 1 <= n < 1000;
        List<String> s = Collections.nCopies(n, x);
        String a = s.get(n - 1);
        //@ check s.size() == n && a == x;
    }

    public static void nCopiesNegative() {
        try {
            Collections.nCopies(-1, "a");
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void enumerations(Collection<String> c) {
        Enumeration<String> e = Collections.enumeration(c);
        boolean b = e.hasMoreElements();
        ArrayList<String> l = Collections.list(e);
        //@ check b == !c.isEmpty() && l != c;
    }

    public static void listOfNone() {
        ArrayList<String> l = Collections.list(Collections.<String>emptyEnumeration());
        int n = l.size();
        //@ check n == 0;
    }

    public static void disjoint(Collection<String> c) {
        try {
            boolean b = Collections.disjoint(c, new ArrayList<String>());
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void addNone(List<String> s) {
        try {
            boolean b = Collections.addAll(s);
            //@ check !b;
        } catch (RuntimeException e) {
        }
    }

    public static void setOfMap() {
        Set<String> s = Collections.newSetFromMap(new HashMap<String, Boolean>());
        //@ check s.isEmpty();
    }

    public static void setOfFullMap(Map<String, Boolean> m) {
        //@ assume !m.isEmpty();
        try {
            Collections.newSetFromMap(m);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void lifo(Deque<String> d) {
        Queue<String> q = Collections.asLifoQueue(d);
        //@ check q.size() == d.size();
    }

    public static void orders() {
        Comparator<String> c = Collections.reverseOrder();
        Comparator<String> d = Collections.reverseOrder(null);
        //@ check c != null && d != null;
    }

    public static void constants() {
        boolean b = Collections.EMPTY_LIST != null && Collections.EMPTY_SET != null && Collections.EMPTY_MAP != null;
        //@ check b;
    }
}
