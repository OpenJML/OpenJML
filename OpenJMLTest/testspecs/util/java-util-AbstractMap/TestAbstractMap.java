import java.util.*;

public class TestAbstractMap {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        entry("k", "v");
        entryCopy("k", "v");
        entryNulls();
        entryOfNull(null);
        fixed("k", "v");
        fixedCopy("k", "v");
        fixedNulls();
        fixedOfNull(null);
        setValue("k", "v", "w");
        setFixed(new AbstractMap.SimpleImmutableEntry<String, String>("k", "v"));
        System.out.println("DONE");
    }

    public static void entry(String k, String v) {
        AbstractMap.SimpleEntry<String, String> e = new AbstractMap.SimpleEntry<String, String>(k, v);
        String a = e.getKey();
        String b = e.getValue();
        //@ check a == k && b == v;
    }

    public static void entryCopy(String k, String v) {
        AbstractMap.SimpleEntry<String, String> d = new AbstractMap.SimpleEntry<String, String>(k, v);
        AbstractMap.SimpleEntry<String, String> e = new AbstractMap.SimpleEntry<String, String>(d);
        String a = e.getKey();
        String b = e.getValue();
        //@ check a == k && b == v;
    }

    public static void entryNulls() {
        AbstractMap.SimpleEntry<@org.jmlspecs.annotation.Nullable String, @org.jmlspecs.annotation.Nullable String> e = new AbstractMap.SimpleEntry<@org.jmlspecs.annotation.Nullable String, @org.jmlspecs.annotation.Nullable String>(null, null);
        /*@ nullable */ String a = e.getKey();
        /*@ nullable */ String b = e.getValue();
        //@ check a == null && b == null;
    }

    public static void entryOfNull(/*@ nullable */ Map.Entry<String, String> d) {
        //@ assume d == null;
        try {
            new AbstractMap.SimpleEntry<String, String>(d);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void fixed(String k, String v) {
        AbstractMap.SimpleImmutableEntry<String, String> e = new AbstractMap.SimpleImmutableEntry<String, String>(k, v);
        String a = e.getKey();
        String b = e.getValue();
        //@ check a == k && b == v;
    }

    public static void fixedCopy(String k, String v) {
        AbstractMap.SimpleImmutableEntry<String, String> d = new AbstractMap.SimpleImmutableEntry<String, String>(k, v);
        AbstractMap.SimpleImmutableEntry<String, String> e = new AbstractMap.SimpleImmutableEntry<String, String>(d);
        String a = e.getKey();
        String b = e.getValue();
        //@ check a == k && b == v;
    }

    public static void fixedNulls() {
        AbstractMap.SimpleImmutableEntry<@org.jmlspecs.annotation.Nullable String, @org.jmlspecs.annotation.Nullable String> e = new AbstractMap.SimpleImmutableEntry<@org.jmlspecs.annotation.Nullable String, @org.jmlspecs.annotation.Nullable String>(null, null);
        /*@ nullable */ String a = e.getKey();
        /*@ nullable */ String b = e.getValue();
        //@ check a == null && b == null;
    }

    public static void fixedOfNull(/*@ nullable */ Map.Entry<String, String> d) {
        //@ assume d == null;
        try {
            new AbstractMap.SimpleImmutableEntry<String, String>(d);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void setValue(String k, String v, String w) {
        AbstractMap.SimpleEntry<String, String> e = new AbstractMap.SimpleEntry<String, String>(k, v);
        String a = e.setValue(w);
        String b = e.getValue();
        //@ check a == v && b == w;
    }

    public static void setFixed(AbstractMap.SimpleImmutableEntry<String, String> x) {
        try {
            x.setValue("w");
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }
}
