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
        System.out.println("DONE");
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
}
