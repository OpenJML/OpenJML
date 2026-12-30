import java.text.*;

public class TestRuleBasedCollator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws ParseException {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        use(new RuleBasedCollator("< a < b"));
        wrong_use_1(new RuleBasedCollator("< a < b"));
        wrong_use_2(new RuleBasedCollator("< a < b"));
        equality(new RuleBasedCollator("< a < b"));
        wrong_equality(new RuleBasedCollator("< a < b"));
        copy(new RuleBasedCollator("< a < b"));
        wrong_copy_1(new RuleBasedCollator("< a < b"));
        wrong_copy_2(new RuleBasedCollator("< a < b"));
        wrong_copy_3(new RuleBasedCollator("< a < b"));
        sameHash((RuleBasedCollator)Collator.getInstance(java.util.Locale.ROOT));
        System.out.println("DONE");
    }

    public static void construct() throws ParseException {
        RuleBasedCollator c = new RuleBasedCollator("< a < b");
        int s = c.getStrength(), d = c.getDecomposition();
        //@ check s == Collator.TERTIARY;
        //@ check d == Collator.CANONICAL_DECOMPOSITION;
    }

    public static void use(RuleBasedCollator c) throws ParseException {
        String r = c.getRules();
        int n = c.compare("a", "b");
        CollationKey k = c.getCollationKey("a");
        String t = k.getSourceString();
        //@ check t == "a";
        CollationElementIterator i = c.getCollationElementIterator("ab");
        //@ check r == c.getRules();
    }

    public static void equality(RuleBasedCollator c) throws ParseException {
        boolean b = c.equals(c), d = c.equals(null);
        //@ check b & !d;
    }

    public static void wrong_construct_1() throws ParseException {
        RuleBasedCollator c = new RuleBasedCollator("< a < b");
        int s = c.getStrength(), d = c.getDecomposition();
        //@ check s != Collator.TERTIARY;
    }

    public static void wrong_construct_2() throws ParseException {
        RuleBasedCollator c = new RuleBasedCollator("< a < b");
        int s = c.getStrength(), d = c.getDecomposition();
        //@ check d != Collator.CANONICAL_DECOMPOSITION;
    }

    public static void wrong_use_1(RuleBasedCollator c) throws ParseException {
        String r = c.getRules();
        int n = c.compare("a", "b");
        CollationKey k = c.getCollationKey("a");
        String t = k.getSourceString();
        //@ check t != "a";
    }

    public static void wrong_use_2(RuleBasedCollator c) throws ParseException {
        String r = c.getRules();
        int n = c.compare("a", "b");
        CollationKey k = c.getCollationKey("a");
        String t = k.getSourceString();
        CollationElementIterator i = c.getCollationElementIterator("ab");
        //@ check r != c.getRules();
    }

    public static void wrong_equality(RuleBasedCollator c) throws ParseException {
        boolean b = c.equals(c), d = c.equals(null);
        //@ check !(b & !d);
    }

    public static void copy(RuleBasedCollator c) throws ParseException {
        Object d = c.clone();
        //@ check d != c;
        //@ check ((RuleBasedCollator)d).getStrength() == c.getStrength();
        CollationElementIterator i = c.getCollationElementIterator(new StringCharacterIterator("ab"));
        CollationElementIterator j = c.getCollationElementIterator(new StringCharacterIterator("ab"));
        //@ check i != j;
    }

    public static void wrong_copy_1(RuleBasedCollator c) throws ParseException {
        Object d = c.clone();
        //@ check d == c;
    }

    public static void wrong_copy_2(RuleBasedCollator c) throws ParseException {
        Object d = c.clone();
        //@ check ((RuleBasedCollator)d).getStrength() != c.getStrength();
    }

    public static void wrong_copy_3(RuleBasedCollator c) throws ParseException {
        Object d = c.clone();
        CollationElementIterator i = c.getCollationElementIterator(new StringCharacterIterator("ab"));
        CollationElementIterator j = c.getCollationElementIterator(new StringCharacterIterator("ab"));
        //@ check i == j;
    }

    public static void sameHash(RuleBasedCollator x) throws ParseException {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }
}
