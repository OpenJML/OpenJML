import java.text.*;

public class TestAttributedCharacterIterator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        runs(new AttributedString("abc").getIterator());
        wrong_runs_1(new AttributedString("abc").getIterator());
        wrong_runs_2(new AttributedString("abc").getIterator());
        wrong_runs_3(new AttributedString("abc").getIterator());
        wrong_runs_4(new AttributedString("abc").getIterator());
        attributeRuns(new AttributedString("abc").getIterator());
        wrong_attributeRuns_1(new AttributedString("abc").getIterator());
        wrong_attributeRuns_2(new AttributedString("abc").getIterator());
        wrong_attributeRuns_3(new AttributedString("abc").getIterator());
        attributes();
        wrong_attributes_1();
        wrong_attributes_2();
        wrong_attributes_3();
        wrong_attributes_4();
        wrong_attributes_5();
        attribute("x");
        wrong_attribute("x");
        sameHash(AttributedCharacterIterator.Attribute.LANGUAGE);
        System.out.println("DONE");
    }

    static class MyAttribute extends AttributedCharacterIterator.Attribute {
        //@ public normal_behavior
        //-RAC@   ensures this.name == name;
        //@ pure
        public MyAttribute(String name) { super(name); }

        //@ public normal_behavior
        //-RAC@   ensures \result == name;
        //@ spec_pure
        public String theName() { return getName(); }

        //@ public behavior
        //@   signals_only java.io.InvalidObjectException;
        //@ pure
        public Object resolve() throws java.io.InvalidObjectException { return readResolve(); }
    }

    public static void runs(AttributedCharacterIterator i) {
        int s = i.getRunStart(), e = i.getRunLimit();
        //@ check i.getBeginIndex() <= s;
        //@ check s <= i.getIndex();
        //@ check i.getIndex() <= e;
        //@ check e <= i.getEndIndex();
    }

    public static void attributeRuns(AttributedCharacterIterator i) {
        int s = i.getRunStart(AttributedCharacterIterator.Attribute.LANGUAGE), e = i.getRunLimit(AttributedCharacterIterator.Attribute.LANGUAGE);
        //@ check s <= e;
        java.util.Set<AttributedCharacterIterator.Attribute> k = i.getAllAttributeKeys();
        int t = i.getRunStart(k), f = i.getRunLimit(k);
        //@ check t <= f;
        /*@ nullable */ Object o = i.getAttribute(AttributedCharacterIterator.Attribute.READING);
        java.util.Map<AttributedCharacterIterator.Attribute,Object> m = i.getAttributes();
        //@ check m != null;
    }

    public static void attributes() {
        AttributedCharacterIterator.Attribute a = AttributedCharacterIterator.Attribute.LANGUAGE;
        //@ check a != AttributedCharacterIterator.Attribute.READING;
        boolean b = a.equals(a);
        //@ check b;
        boolean c = a.equals(AttributedCharacterIterator.Attribute.READING);
        //@ check !c;
        boolean d = a.equals(null);
        //@ check !d;
        String s = a.toString();
        //@ check s != null;
    }

    public static void wrong_runs_1(AttributedCharacterIterator i) {
        int s = i.getRunStart(), e = i.getRunLimit();
        //@ check !(i.getBeginIndex() <= s);
    }

    public static void wrong_runs_2(AttributedCharacterIterator i) {
        int s = i.getRunStart(), e = i.getRunLimit();
        //@ check !(s <= i.getIndex());
    }

    public static void wrong_runs_3(AttributedCharacterIterator i) {
        int s = i.getRunStart(), e = i.getRunLimit();
        //@ check !(i.getIndex() <= e);
    }

    public static void wrong_runs_4(AttributedCharacterIterator i) {
        int s = i.getRunStart(), e = i.getRunLimit();
        //@ check !(e <= i.getEndIndex());
    }

    public static void wrong_attributeRuns_1(AttributedCharacterIterator i) {
        int s = i.getRunStart(AttributedCharacterIterator.Attribute.LANGUAGE), e = i.getRunLimit(AttributedCharacterIterator.Attribute.LANGUAGE);
        //@ check !(s <= e);
    }

    public static void wrong_attributeRuns_2(AttributedCharacterIterator i) {
        int s = i.getRunStart(AttributedCharacterIterator.Attribute.LANGUAGE), e = i.getRunLimit(AttributedCharacterIterator.Attribute.LANGUAGE);
        java.util.Set<AttributedCharacterIterator.Attribute> k = i.getAllAttributeKeys();
        int t = i.getRunStart(k), f = i.getRunLimit(k);
        //@ check !(t <= f);
    }

    public static void wrong_attributeRuns_3(AttributedCharacterIterator i) {
        int s = i.getRunStart(AttributedCharacterIterator.Attribute.LANGUAGE), e = i.getRunLimit(AttributedCharacterIterator.Attribute.LANGUAGE);
        java.util.Set<AttributedCharacterIterator.Attribute> k = i.getAllAttributeKeys();
        int t = i.getRunStart(k), f = i.getRunLimit(k);
        /*@ nullable */ Object o = i.getAttribute(AttributedCharacterIterator.Attribute.READING);
        java.util.Map<AttributedCharacterIterator.Attribute,Object> m = i.getAttributes();
        //@ check m == null;
    }

    public static void wrong_attributes_1() {
        AttributedCharacterIterator.Attribute a = AttributedCharacterIterator.Attribute.LANGUAGE;
        //@ check a == AttributedCharacterIterator.Attribute.READING;
    }

    public static void wrong_attributes_2() {
        AttributedCharacterIterator.Attribute a = AttributedCharacterIterator.Attribute.LANGUAGE;
        boolean b = a.equals(a);
        //@ check !b;
    }

    public static void wrong_attributes_3() {
        AttributedCharacterIterator.Attribute a = AttributedCharacterIterator.Attribute.LANGUAGE;
        boolean b = a.equals(a);
        boolean c = a.equals(AttributedCharacterIterator.Attribute.READING);
        //@ check c;
    }

    public static void wrong_attributes_4() {
        AttributedCharacterIterator.Attribute a = AttributedCharacterIterator.Attribute.LANGUAGE;
        boolean b = a.equals(a);
        boolean c = a.equals(AttributedCharacterIterator.Attribute.READING);
        boolean d = a.equals(null);
        //@ check d;
    }

    public static void wrong_attributes_5() {
        AttributedCharacterIterator.Attribute a = AttributedCharacterIterator.Attribute.LANGUAGE;
        boolean b = a.equals(a);
        boolean c = a.equals(AttributedCharacterIterator.Attribute.READING);
        boolean d = a.equals(null);
        String s = a.toString();
        //@ check s == null;
    }

    public static void attribute(String s) {
        MyAttribute a = new MyAttribute(s);
        String n = a.theName();
        //@ check n == s;
        try { a.resolve(); } catch (java.io.InvalidObjectException e) { }
    }

    public static void wrong_attribute(String s) {
        MyAttribute a = new MyAttribute(s);
        String n = a.theName();
        //@ check n != s;
        try { a.resolve(); } catch (java.io.InvalidObjectException e) { }
    }

    public static void sameHash(AttributedCharacterIterator.Attribute x) {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }
}
