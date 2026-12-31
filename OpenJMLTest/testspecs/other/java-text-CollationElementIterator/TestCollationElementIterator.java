import java.text.*;

public class TestCollationElementIterator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws ParseException {
        parts();
        wrong_parts_1();
        wrong_parts_2();
        wrong_parts_3();
        iterate(new RuleBasedCollator("< a < b").getCollationElementIterator("ab"));
        wrong_iterate(new RuleBasedCollator("< a < b").getCollationElementIterator("ab"));
        expansion(new RuleBasedCollator("< a < b").getCollationElementIterator("ab"), 0x10000);
        wrong_expansion(new RuleBasedCollator("< a < b").getCollationElementIterator("ab"), 0x10000);
        position(new RuleBasedCollator("< a < b").getCollationElementIterator("ab"));
        wrong_position(new RuleBasedCollator("< a < b").getCollationElementIterator("ab"));
        System.out.println("DONE");
    }

    public static void parts() throws ParseException {
        int p = CollationElementIterator.primaryOrder(0x20304), s = CollationElementIterator.secondaryOrder(0x20304), t = CollationElementIterator.tertiaryOrder(0x20304);
        //@ check p == 2;
        //@ check s == 3;
        //@ check t == 4;
    }

    public static void iterate(CollationElementIterator i) throws ParseException {
        int n = i.next();
        int k = i.getOffset();
        //@ check k >= 0;
        i.reset();
        i.setText("ba");
        n = i.previous();
    }

    public static void wrong_parts_1() throws ParseException {
        int p = CollationElementIterator.primaryOrder(0x20304), s = CollationElementIterator.secondaryOrder(0x20304), t = CollationElementIterator.tertiaryOrder(0x20304);
        //@ check p != 2;
    }

    public static void wrong_parts_2() throws ParseException {
        int p = CollationElementIterator.primaryOrder(0x20304), s = CollationElementIterator.secondaryOrder(0x20304), t = CollationElementIterator.tertiaryOrder(0x20304);
        //@ check s != 3;
    }

    public static void wrong_parts_3() throws ParseException {
        int p = CollationElementIterator.primaryOrder(0x20304), s = CollationElementIterator.secondaryOrder(0x20304), t = CollationElementIterator.tertiaryOrder(0x20304);
        //@ check t != 4;
    }

    public static void wrong_iterate(CollationElementIterator i) throws ParseException {
        int n = i.next();
        int k = i.getOffset();
        //@ check !(k >= 0);
        i.reset();
        i.setText("ba");
        n = i.previous();
    }

    public static void expansion(CollationElementIterator i, int order) throws ParseException {
        int n = i.getMaxExpansion(order);
        //@ check n >= 1;
    }

    public static void position(CollationElementIterator i) throws ParseException {
        i.setText(new StringCharacterIterator("bab"));
        i.setOffset(1);
        int k = i.getOffset();
        //@ check k >= 0;
    }

    public static void wrong_expansion(CollationElementIterator i, int order) throws ParseException {
        int n = i.getMaxExpansion(order);
        //@ check !(n >= 1);
    }

    public static void wrong_position(CollationElementIterator i) throws ParseException {
        i.setText(new StringCharacterIterator("bab"));
        i.setOffset(1);
        int k = i.getOffset();
        //@ check !(k >= 0);
    }
}
