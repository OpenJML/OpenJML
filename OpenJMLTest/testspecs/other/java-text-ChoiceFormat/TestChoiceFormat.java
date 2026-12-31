import java.text.*;

public class TestChoiceFormat {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct("x");
        wrong_construct_1("x");
        wrong_construct_2("x");
        wrong_construct_3("x");
        wrong_construct_4("x");
        wrong_construct_5("x");
        setChoices(new ChoiceFormat("0#a|1#b"));
        wrong_setChoices_1(new ChoiceFormat("0#a|1#b"));
        wrong_setChoices_2(new ChoiceFormat("0#a|1#b"));
        lengths();
        wrong_lengths();
        setLengths(new ChoiceFormat("0#a|1#b"));
        wrong_setLengths(new ChoiceFormat("0#a|1#b"));
        pattern(new ChoiceFormat("0#a|1#b"));
        wrong_pattern_1(new ChoiceFormat("0#a|1#b"));
        wrong_pattern_2(new ChoiceFormat("0#a|1#b"));
        wrong_pattern_3(new ChoiceFormat("0#a|1#b"));
        wrong_pattern_4(new ChoiceFormat("0#a|1#b"));
        doubles();
        wrong_doubles_1();
        wrong_doubles_2();
        wrong_doubles_3();
        overrides(new ChoiceFormat("0#a|1#b"), 1, new StringBuffer());
        System.out.println("DONE");
    }

    public static void construct(String s) {
        double[] l = { 1.0, 2.0 };
        String[] f = { s, "y" };
        ChoiceFormat c = new ChoiceFormat(l, f);
        double[] m = c.getLimits();
        //@ check m.length == 2;
        //@ check m != l;
        //@ check m[1] == 2.0;
        Object[] g = c.getFormats();
        //@ check g.length == 2;
        //@ check g[0] == s;
    }

    public static void setChoices(ChoiceFormat c) {
        c.setChoices(new double[]{ 3.0 }, new String[]{ "z" });
        double[] m = c.getLimits();
        //@ check m.length == 1;
        Object[] g = c.getFormats();
        //@ check g[0] == "z";
    }

    public static void lengths() {
        boolean thrown = false;
        try { new ChoiceFormat(new double[1], new String[]{ }); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void setLengths(ChoiceFormat c) {
        boolean thrown = false;
        try { c.setChoices(new double[1], new String[]{ }); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void pattern(ChoiceFormat c) {
        String s = c.toPattern();
        //@ check s != null;
        c.applyPattern(s);
        Number n = c.parse("b", new ParsePosition(0));
        //@ check n instanceof Double;
        StringBuffer b = new StringBuffer();
        StringBuffer d = c.format(5L, b, new FieldPosition(0));
        //@ check d == b;
        Object k = c.clone();
        //@ check k != c;
    }

    public static void doubles() {
        double d = ChoiceFormat.nextDouble(2.0);
        //@ check d >= 2.0;
        d = ChoiceFormat.previousDouble(2.0);
        //@ check d <= 2.0;
        d = ChoiceFormat.nextDouble(2.0, true);
        //@ check d >= 2.0;
    }

    public static void wrong_construct_1(String s) {
        double[] l = { 1.0, 2.0 };
        String[] f = { s, "y" };
        ChoiceFormat c = new ChoiceFormat(l, f);
        double[] m = c.getLimits();
        //@ check m.length != 2;
    }

    public static void wrong_construct_2(String s) {
        double[] l = { 1.0, 2.0 };
        String[] f = { s, "y" };
        ChoiceFormat c = new ChoiceFormat(l, f);
        double[] m = c.getLimits();
        //@ check m == l;
    }

    public static void wrong_construct_3(String s) {
        double[] l = { 1.0, 2.0 };
        String[] f = { s, "y" };
        ChoiceFormat c = new ChoiceFormat(l, f);
        double[] m = c.getLimits();
        //@ check m[1] != 2.0;
    }

    public static void wrong_construct_4(String s) {
        double[] l = { 1.0, 2.0 };
        String[] f = { s, "y" };
        ChoiceFormat c = new ChoiceFormat(l, f);
        double[] m = c.getLimits();
        Object[] g = c.getFormats();
        //@ check g.length != 2;
    }

    public static void wrong_construct_5(String s) {
        double[] l = { 1.0, 2.0 };
        String[] f = { s, "y" };
        ChoiceFormat c = new ChoiceFormat(l, f);
        double[] m = c.getLimits();
        Object[] g = c.getFormats();
        //@ check g[0] != s;
    }

    public static void wrong_setChoices_1(ChoiceFormat c) {
        c.setChoices(new double[]{ 3.0 }, new String[]{ "z" });
        double[] m = c.getLimits();
        //@ check m.length != 1;
    }

    public static void wrong_setChoices_2(ChoiceFormat c) {
        c.setChoices(new double[]{ 3.0 }, new String[]{ "z" });
        double[] m = c.getLimits();
        Object[] g = c.getFormats();
        //@ check g[0] != "z";
    }

    public static void wrong_lengths() {
        boolean thrown = false;
        try { new ChoiceFormat(new double[1], new String[]{ }); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_setLengths(ChoiceFormat c) {
        boolean thrown = false;
        try { c.setChoices(new double[1], new String[]{ }); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_pattern_1(ChoiceFormat c) {
        String s = c.toPattern();
        //@ check s == null;
    }

    public static void wrong_pattern_2(ChoiceFormat c) {
        String s = c.toPattern();
        c.applyPattern(s);
        Number n = c.parse("b", new ParsePosition(0));
        //@ check !(n instanceof Double);
    }

    public static void wrong_pattern_3(ChoiceFormat c) {
        String s = c.toPattern();
        c.applyPattern(s);
        Number n = c.parse("b", new ParsePosition(0));
        StringBuffer b = new StringBuffer();
        StringBuffer d = c.format(5L, b, new FieldPosition(0));
        //@ check d != b;
    }

    public static void wrong_pattern_4(ChoiceFormat c) {
        String s = c.toPattern();
        c.applyPattern(s);
        Number n = c.parse("b", new ParsePosition(0));
        StringBuffer b = new StringBuffer();
        StringBuffer d = c.format(5L, b, new FieldPosition(0));
        Object k = c.clone();
        //@ check k == c;
    }

    public static void wrong_doubles_1() {
        double d = ChoiceFormat.nextDouble(2.0);
        //@ check !(d >= 2.0);
    }

    public static void wrong_doubles_2() {
        double d = ChoiceFormat.nextDouble(2.0);
        d = ChoiceFormat.previousDouble(2.0);
        //@ check !(d <= 2.0);
    }

    public static void wrong_doubles_3() {
        double d = ChoiceFormat.nextDouble(2.0);
        d = ChoiceFormat.previousDouble(2.0);
        d = ChoiceFormat.nextDouble(2.0, true);
        //@ check !(d >= 2.0);
    }

    public static void overrides(ChoiceFormat f, double d, StringBuffer b) {
        StringBuffer r = f.format(d, b, new FieldPosition(0));
        boolean e = f.equals(f);
        int h = f.hashCode();
        int k = f.hashCode();
        //@ check r == b & e;
        //+RAC@ check h == k; // ESC does not prove it
    }
}
