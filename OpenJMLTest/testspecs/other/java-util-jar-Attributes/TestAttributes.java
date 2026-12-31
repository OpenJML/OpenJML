import java.util.jar.*;
import java.util.*;

public class TestAttributes {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create();
        copy(sample());
        put(sample(), Attributes.Name.SEALED, "x");
        remove(sample(), Attributes.Name.SEALED);
        clear(sample());
        views(sample());
        byName(sample());
        names();
        badSize();
        nullCopy(null);
        nullName(null);
        System.out.println("DONE");
    }

    static Attributes sample() {
        Attributes a = new Attributes();
        a.put(Attributes.Name.SEALED, "true");
        return a;
    }

    public static void create() {
        Attributes a = new Attributes();
        Attributes b = new Attributes(5);
        int n = a.size();
        boolean e = b.isEmpty();
        //@ check n == 0 && e;
    }

    public static void copy(Attributes a) {
        Attributes b = new Attributes(a);
        Attributes c = (Attributes)a.clone();
        int n = a.size();
        int m = b.size();
        //@ check n == m && a != c;
    }

    public static void put(Attributes a, Attributes.Name k, String s) {
        a.put(k, s);
        /*@ nullable */ Object r = a.get(k);
        boolean b = a.containsKey(k);
        /*@ nullable */ String v = a.getValue(k);
        //@ check r == s && b && v == s;
    }

    public static void remove(Attributes a, Attributes.Name k) {
        a.remove(k);
        boolean b = a.containsKey(k);
        //@ check !b;
    }

    public static void clear(Attributes a) {
        a.clear();
        int n = a.size();
        //@ check n == 0;
    }

    public static void views(Attributes a) {
        int n = a.size();
        int k = a.keySet().size();
        int v = a.values().size();
        int e = a.entrySet().size();
        //@ check n == k && n == v && n == e;
    }

    public static void byName(Attributes a) {
        try {
            /*@ nullable */ String o = a.putValue("Key", "v");
            /*@ nullable */ String s = a.getValue("Key");
            int n = a.size();
            //@ check n > 0;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void names() {
        try {
            Attributes.Name n = new Attributes.Name("Key");
            boolean b = n.equals(n);
            boolean c = n.equals("Key");
            String s = n.toString();
            int h = n.hashCode();
            //@ check b && !c;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badSize() {
        try {
            new Attributes(-1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullCopy(/*@ nullable */ Attributes z) {
        //@ assume z == null;
        try {
            new Attributes(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullName(/*@ nullable */ String z) {
        //@ assume z == null;
        try {
            new Attributes.Name(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
