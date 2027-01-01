import java.util.*;

public class TestEnumSet {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        noneOf();
        allOf();
        of1(Color.RED);
        of2();
        ofSame(Color.RED);
        of3();
        of4(Color.RED);
        of5(Color.RED, Color.BLUE);
        ofMany(new Color[]{Color.RED, Color.BLUE});
        ofNull(null);
        ofNull2(null);
        noneOfNull(null);
        range();
        rangeSymbolic(Color.RED, Color.GREEN);
        badRange();
        copyOf(EnumSet.of(Color.RED, Color.BLUE));
        copy(EnumSet.of(Color.RED, Color.BLUE));
        copyOfList(List.of(Color.RED, Color.RED));
        copyOfEmpty();
        complementOf(EnumSet.of(Color.RED, Color.BLUE));
        add(EnumSet.of(Color.RED, Color.BLUE));
        remove(EnumSet.of(Color.RED, Color.BLUE));
        System.out.println("DONE");
    }

    enum Color { RED, GREEN, BLUE }

    public static void noneOf() {
        EnumSet<Color> s = EnumSet.noneOf(Color.class);
        boolean b = s.isEmpty();
        //@ check b && s.size() == 0;
    }

    public static void allOf() {
        EnumSet<Color> s = EnumSet.allOf(Color.class);
        //@ check s != null;
    }

    public static void of1(Color c) {
        EnumSet<Color> s = EnumSet.of(c);
        boolean b = s.contains(c);
        boolean d = s.contains(null);
        //@ check b && !d && s.size() == 1;
    }

    public static void of2() {
        EnumSet<Color> s = EnumSet.of(Color.RED, Color.GREEN);
        int n = s.size();
        boolean b = s.contains(Color.BLUE);
        //@ check n == 2 && !b;
    }

    public static void ofSame(Color c) {
        EnumSet<Color> s = EnumSet.of(c, c);
        int n = s.size();
        //@ check n == 1;
    }

    public static void of3() {
        EnumSet<Color> s = EnumSet.of(Color.RED, Color.GREEN, Color.BLUE);
        int n = s.size();
        //@ check n == 3;
    }

    public static void of4(Color c) {
        EnumSet<Color> s = EnumSet.of(c, c, c, c);
        int n = s.size();
        //@ check n == 1;
    }

    public static void of5(Color a, Color b) {
        EnumSet<Color> s = EnumSet.of(a, b, a, b, b);
        int n = s.size();
        boolean c = s.contains(b);
        //@ check c && n <= 2;
    }

    public static void ofMany(Color[] a) {
        EnumSet<Color> s = EnumSet.of(Color.GREEN, a);
        int n = s.size();
        boolean b = s.contains(Color.GREEN);
        //@ check b && 1 <= n && n <= a.length + 1;
    }

    public static void ofNull(/*@ nullable */ Color c) {
        //@ assume c == null;
        try {
            EnumSet.of(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofNull2(/*@ nullable */ Color c) {
        //@ assume c == null;
        try {
            EnumSet.of(Color.RED, c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void noneOfNull(/*@ nullable */ Class<Color> c) {
        //@ assume c == null;
        try {
            EnumSet.noneOf(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void range() {
        EnumSet<Color> s = EnumSet.range(Color.RED, Color.BLUE);
        int n = s.size();
        //@ check n == 3;
    }

    public static void rangeSymbolic(Color a, Color b) {
        //@ assume a.ordinal() <= b.ordinal();
        EnumSet<Color> s = EnumSet.range(a, b);
        boolean c = s.contains(a) && s.contains(b);
        //@ check c;
    }

    public static void badRange() {
        try {
            EnumSet.range(Color.BLUE, Color.RED);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void copyOf(EnumSet<Color> s) {
        EnumSet<Color> c = EnumSet.copyOf(s);
        //@ check c != s && c.size() == s.size();
    }

    public static void copy(EnumSet<Color> s) {
        EnumSet<Color> c = s.clone();
        //@ check c != s && c.size() == s.size();
    }

    public static void copyOfList(List<Color> c) {
        //@ assume c.size() == 2 && !c.contains(Color.BLUE);
        //-RAC@ assume !c.containsNull && !c.containsObject(null);
        EnumSet<Color> s = EnumSet.copyOf(c);
        //@ check !s.isEmpty() && s.size() <= 2;
    }

    public static void copyOfEmpty() {
        ArrayList<Color> c = new ArrayList<Color>();
        try {
            EnumSet.copyOf(c);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void complementOf(EnumSet<Color> s) {
        //@ assume s.contains(Color.RED);
        EnumSet<Color> c = EnumSet.complementOf(s);
        boolean b = c.contains(Color.RED);
        //@ check !b;
    }

    public static void add(EnumSet<Color> s) {
        s.add(Color.GREEN);
        boolean b = s.contains(Color.GREEN);
        //@ check b;
    }

    public static void remove(EnumSet<Color> s) {
        Set<Color> r = s; // for the specification of Set.remove (#1537)
        r.remove(Color.RED);
        boolean b = r.contains(Color.RED);
        //@ check !b;
    }
}
