import java.util.*;

public class TestCollectionsLists {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        reverse(sample());
        swap(sample());
        swapOut(sample());
        fill(sample(), "z");
        copy(sample(), sample());
        copyShort(sample());
        rotate(sample());
        replaceAll(sample());
        shuffle(sample());
        subLists(sample(), List.of("b"));
        search(sample(), "b");
        extremes(List.of("b", "a"));
        minOfNone();
        maxOfNone();
        reverseNull(null);
        shuffleNull(null);
        rotateNull(null);
        swapNull(null);
        fillNull(null);
        System.out.println("DONE");
    }

    static List<String> sample() {
        ArrayList<String> s = new ArrayList<String>();
        s.add("a");
        s.add("b");
        s.add("c");
        return s;
    }

    public static void reverse(List<String> s) {
        //@ assume s.size() == 3;
        String a = s.get(0);
        String b = s.get(1);
        Collections.reverse(s);
        String c = s.get(2);
        String d = s.get(1);
        //@ check s.size() == 3 && a == c && b == d;
    }

    public static void swap(List<String> s) {
        //@ assume s.size() == 3;
        String a = s.get(0);
        String b = s.get(1);
        String x = s.get(2);
        Collections.swap(s, 0, 2);
        String c = s.get(2);
        String d = s.get(1);
        String e = s.get(0);
        //@ check a == c && b == d && x == e;
    }

    public static void swapOut(List<String> s) {
        try {
            Collections.swap(s, 0, s.size());
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void fill(List<String> s, String x) {
        //@ assume s.size() == 3;
        Collections.fill(s, x);
        String a = s.get(2);
        //@ check a == x && s.size() == 3;
    }

    public static void copy(List<String> s, List<String> d) {
        //@ assume s.size() == 2 && d.size() == 3 || s.size() == 3 && d.size() == 3;
        //-RAC@ assume !s.containsNull;
        String a = s.get(1);
        Collections.copy(d, s);
        String b = d.get(1);
        //@ check a == b && d.size() == 3;
    }

    public static void copyShort(List<String> s) {
        //@ assume s.size() > 0;
        //-RAC@ assume !s.containsNull;
        ArrayList<String> d = new ArrayList<String>();
        try {
            Collections.copy(d, s);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void rotate(List<String> s) {
        //@ assume s.size() == 3;
        String a = s.get(0);
        String b = s.get(2);
        Collections.rotate(s, 1);
        String c = s.get(1);
        String d = s.get(0);
        //@ check a == c && b == d;
    }

    public static void replaceAll(List<String> s) {
        //@ assume s.size() == 3;
        String a = s.get(1);
        boolean r = Collections.replaceAll(s, "b", "x");
        String b = s.get(1);
        //@ check s.size() == 3 && (!r ==> a == b);
    }

    public static void shuffle(List<String> s) {
        int n = s.size();
        Collections.shuffle(s);
        Collections.shuffle(s, new Random(5));
        //@ check s.size() == n;
    }

    public static void subLists(List<String> s, List<String> p) {
        int i = Collections.indexOfSubList(s, p);
        int j = Collections.lastIndexOfSubList(s, p);
        //@ check i <= s.size() - p.size() || i == -1;
        //@ check -1 <= j;
    }

    public static void search(List<String> s, String x) {
        try {
            int i = Collections.binarySearch(s, x);
            //@ check i < s.size() && i >= -s.size() - 1;
        } catch (RuntimeException e) {
        }
    }

    public static void extremes(Collection<String> c) {
        //@ assume !c.isEmpty();
        try {
            String a = Collections.min(c);
            String b = Collections.max(c);
            //@ check a != null && b != null;
        } catch (RuntimeException e) {
        }
    }

    public static void minOfNone() {
        ArrayList<String> c = new ArrayList<String>();
        try {
            Collections.min(c);
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void maxOfNone() {
        ArrayList<String> c = new ArrayList<String>();
        try {
            Collections.max(c);
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void reverseNull(/*@ nullable */ List<String> s) {
        //@ assume s == null;
        try {
            Collections.reverse(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void shuffleNull(/*@ nullable */ List<String> s) {
        //@ assume s == null;
        try {
            Collections.shuffle(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void rotateNull(/*@ nullable */ List<String> s) {
        //@ assume s == null;
        try {
            Collections.rotate(s, 1);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void swapNull(/*@ nullable */ List<String> s) {
        //@ assume s == null;
        try {
            Collections.swap(s, 0, 0);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void fillNull(/*@ nullable */ List<String> s) {
        //@ assume s == null;
        try {
            Collections.fill(s, "a");
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
