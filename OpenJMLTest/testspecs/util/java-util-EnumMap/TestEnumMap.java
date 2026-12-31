import java.util.*;

public class TestEnumMap {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        put(Color.RED, "r");
        putOther(sample());
        putNullValue(sample());
        putNullKey(sample());
        getNull(sample());
        remove(sample());
        clear(sample());
        containsValue(sample());
        copy(sample());
        ofEnumMap(sample());
        ofMap(new HashMap<Color, String>(sample()));
        ofEmptyMap();
        nullClass(null);
        nullMap(null);
        views(sample());
        putAll(sample());
        System.out.println("DONE");
    }

    enum Color { RED, GREEN, BLUE }
    static EnumMap<Color, String> sample() {
        EnumMap<Color, String> m = new EnumMap<Color, String>(Color.class);
        m.put(Color.RED, "r");
        m.put(Color.BLUE, "b");
        return m;
    }

    public static void empty() {
        EnumMap<Color, String> m = new EnumMap<Color, String>(Color.class);
        boolean b = m.isEmpty();
        int n = m.size();
        //@ check b && n == 0;
    }

    public static void put(Color c, String s) {
        EnumMap<Color, String> m = new EnumMap<Color, String>(Color.class);
        /*@ nullable */ String a = m.put(c, s);
        /*@ nullable */ String b = m.get(c);
        //@ check a == null && b == s && m.size() == 1;
    }

    public static void putOther(EnumMap<Color, String> m) {
        /*@ nullable */ String a = m.get(Color.RED);
        m.put(Color.GREEN, "g");
        /*@ nullable */ String b = m.get(Color.RED);
        //@ check a == b;
    }

    public static void putNullValue(EnumMap<Color, String> m) {
        m.put(Color.GREEN, null);
        boolean b = m.containsKey(Color.GREEN);
        /*@ nullable */ String s = m.get(Color.GREEN);
        //@ check b && s == null;
    }

    public static void putNullKey(EnumMap<Color, String> m) {
        try {
            m.put(null, "x");
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void getNull(EnumMap<Color, String> m) {
        /*@ nullable */ String s = m.get(null);
        boolean b = m.containsKey(null);
        //@ check s == null && !b;
    }

    public static void remove(EnumMap<Color, String> m) {
        m.put(Color.RED, "x");
        int n = m.size();
        /*@ nullable */ String s = m.remove(Color.RED);
        boolean b = m.containsKey(Color.RED);
        //@ check s == "x" && !b && m.size() == n - 1;
    }

    public static void clear(EnumMap<Color, String> m) {
        m.clear();
        boolean b = m.isEmpty();
        //@ check b;
    }

    public static void containsValue(EnumMap<Color, String> m) {
        m.put(Color.RED, "x");
        boolean b = m.containsValue("x");
        //@ check b;
    }

    public static void copy(EnumMap<Color, String> m) {
        EnumMap<Color, String> c = m.clone();
        /*@ nullable */ String a = m.get(Color.RED);
        /*@ nullable */ String b = c.get(Color.RED);
        //@ check c != m && c.size() == m.size() && a == b;
    }

    public static void ofEnumMap(EnumMap<Color, String> m) {
        EnumMap<Color, String> c = new EnumMap<Color, String>(m);
        /*@ nullable */ String a = m.get(Color.RED);
        /*@ nullable */ String b = c.get(Color.RED);
        //@ check c.size() == m.size() && a == b;
    }

    public static void ofMap(Map<Color, String> h) {
        //@ assume h.size() == 2;
        //-RAC@ assume !h.nullPresent;
        EnumMap<Color, String> c = new EnumMap<Color, String>(h);
        //@ check c.size() == 2;
    }

    public static void ofEmptyMap() {
        HashMap<Color, String> h = new HashMap<Color, String>();
        try {
            new EnumMap<Color, String>(h);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullClass(/*@ nullable */ Class<Color> c) {
        //@ assume c == null;
        try {
            new EnumMap<Color, String>(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullMap(/*@ nullable */ Map<Color, String> h) {
        //@ assume h == null;
        try {
            new EnumMap<Color, String>(h);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void views(EnumMap<Color, String> m) {
        int k = m.keySet().size();
        int v = m.values().size();
        int e = m.entrySet().size();
        //@ check k == m.size() && v == m.size() && e == m.size();
    }

    public static void putAll(EnumMap<Color, String> m) {
        EnumMap<Color, String> c = new EnumMap<Color, String>(Color.class);
        c.putAll(m);
        boolean b = m.containsKey(Color.RED);
        boolean d = c.containsKey(Color.RED);
        int n = c.size();
        //@ check b == d && n >= 0;
    }
}
