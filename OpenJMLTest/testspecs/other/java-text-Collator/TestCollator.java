import java.text.*;

public class TestCollator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        strength(Collator.getInstance(java.util.Locale.ROOT));
        wrong_strength_1(Collator.getInstance(java.util.Locale.ROOT));
        wrong_strength_2(Collator.getInstance(java.util.Locale.ROOT));
        badStrength(Collator.getInstance(java.util.Locale.ROOT));
        wrong_badStrength(Collator.getInstance(java.util.Locale.ROOT));
        badDecomposition(Collator.getInstance(java.util.Locale.ROOT));
        wrong_badDecomposition(Collator.getInstance(java.util.Locale.ROOT));
        compare(Collator.getInstance(java.util.Locale.ROOT), "s");
        wrong_compare(Collator.getInstance(java.util.Locale.ROOT), "s");
        equality(Collator.getInstance(java.util.Locale.ROOT));
        wrong_equality_1(Collator.getInstance(java.util.Locale.ROOT));
        wrong_equality_2(Collator.getInstance(java.util.Locale.ROOT));
        wrong_equality_3(Collator.getInstance(java.util.Locale.ROOT));
        wrong_equality_4(Collator.getInstance(java.util.Locale.ROOT));
        initial();
        wrong_initial_1();
        wrong_initial_2();
        instances();
        wrong_instances_1();
        wrong_instances_2();
        System.out.println("DONE");
    }

    static class MyCollator extends Collator {
        //@ public normal_behavior
        //@   ensures getStrength() == TERTIARY & getDecomposition() == CANONICAL_DECOMPOSITION;
        //@ pure
        public MyCollator() { }
        public int compare(String source, String target) { return 0; }
        public CollationKey getCollationKey(String source) { return Collator.getInstance().getCollationKey(source); }
        @org.jmlspecs.annotation.SkipEsc
        public int hashCode() { return 1; }
    }

    public static void strength(Collator c) {
        c.setDecomposition(Collator.FULL_DECOMPOSITION);
        c.setStrength(Collator.PRIMARY);
        //@ check c.getStrength() == 0;
        //@ check c.getDecomposition() == 2;
    }

    public static void badStrength(Collator c) {
        boolean thrown = false;
        try { c.setStrength(4); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badDecomposition(Collator c) {
        boolean thrown = false;
        try { c.setDecomposition(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void compare(Collator c, String s) {
        int n = c.compare(s, "t");
        int m = c.compare((Object)s, (Object)"t");
        boolean b = c.equals(s, "t");
        CollationKey k = c.getCollationKey(s);
        //@ check k.getSourceString() == s;
    }

    public static void equality(Collator c) {
        boolean b = c.equals(c);
        //@ check b;
        boolean d = c.equals(null);
        //@ check !d;
        Collator e = (Collator)c.clone();
        //@ check e != c;
        //@ check e.getStrength() == c.getStrength();
    }

    public static void wrong_strength_1(Collator c) {
        c.setDecomposition(Collator.FULL_DECOMPOSITION);
        c.setStrength(Collator.PRIMARY);
        //@ check c.getStrength() != 0;
    }

    public static void wrong_strength_2(Collator c) {
        c.setDecomposition(Collator.FULL_DECOMPOSITION);
        c.setStrength(Collator.PRIMARY);
        //@ check c.getDecomposition() != 2;
    }

    public static void wrong_badStrength(Collator c) {
        boolean thrown = false;
        try { c.setStrength(4); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badDecomposition(Collator c) {
        boolean thrown = false;
        try { c.setDecomposition(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_compare(Collator c, String s) {
        int n = c.compare(s, "t");
        int m = c.compare((Object)s, (Object)"t");
        boolean b = c.equals(s, "t");
        CollationKey k = c.getCollationKey(s);
        //@ check k.getSourceString() != s;
    }

    public static void wrong_equality_1(Collator c) {
        boolean b = c.equals(c);
        //@ check !b;
    }

    public static void wrong_equality_2(Collator c) {
        boolean b = c.equals(c);
        boolean d = c.equals(null);
        //@ check d;
    }

    public static void wrong_equality_3(Collator c) {
        boolean b = c.equals(c);
        boolean d = c.equals(null);
        Collator e = (Collator)c.clone();
        //@ check e == c;
    }

    public static void wrong_equality_4(Collator c) {
        boolean b = c.equals(c);
        boolean d = c.equals(null);
        Collator e = (Collator)c.clone();
        //@ check e.getStrength() != c.getStrength();
    }

    public static void initial() {
        Collator c = new MyCollator();
        int s = c.getStrength(), d = c.getDecomposition();
        //@ check s == Collator.TERTIARY;
        //@ check d == Collator.CANONICAL_DECOMPOSITION;
    }

    public static void instances() {
        Collator a = Collator.getInstance(), b = Collator.getInstance();
        //@ check a != b;
        java.util.Locale[] l = Collator.getAvailableLocales();
        if (l.length == 0) return;
        java.util.Locale x = l[0];
        //@ check x != null;
    }

    public static void wrong_initial_1() {
        Collator c = new MyCollator();
        int s = c.getStrength(), d = c.getDecomposition();
        //@ check s != Collator.TERTIARY;
    }

    public static void wrong_initial_2() {
        Collator c = new MyCollator();
        int s = c.getStrength(), d = c.getDecomposition();
        //@ check d != Collator.CANONICAL_DECOMPOSITION;
    }

    public static void wrong_instances_1() {
        Collator a = Collator.getInstance(), b = Collator.getInstance();
        //@ check a == b;
    }

    public static void wrong_instances_2() {
        Collator a = Collator.getInstance(), b = Collator.getInstance();
        java.util.Locale[] l = Collator.getAvailableLocales();
        if (l.length == 0) return;
        java.util.Locale x = l[0];
        //@ check x == null;
    }
}
