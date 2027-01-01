import java.util.*;

public class TestLocale {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        make();
        ofNull1();
        ofNull2();
        ofNull3();
        tagNull();
        defaults(Locale.of("en", "US"));
        categoryNull();
        setNull();
        extensions(Locale.of("en", "US"));
        badKey(Locale.of("en", "US"));
        badType(Locale.of("en", "US"));
        typeNull(Locale.of("en", "US"));
        names(Locale.of("en", "US"));
        displayNull(Locale.of("en", "US"));
        caseFold();
        caseFoldNull();
        countries();
        build(Locale.of("en", "US"));
        builderNull();
        keyNull();
        attributeNull();
        range();
        rangeNull();
        badWeight();
        parseNull();
        match();
        lookupNull();
        System.out.println("DONE");
    }

    public static void make() {
        Locale a = Locale.of("en");
        Locale b = Locale.of("en", "US", "x");
        Locale c = Locale.forLanguageTag("en-US");
        String s = b.toLanguageTag();
        //@ check a != null && s != null && c != null;
    }

    public static void ofNull1() {
        try {
            Locale.of((String)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofNull2() {
        try {
            Locale.of("a", null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofNull3() {
        try {
            Locale.of("a", "b", null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void tagNull() {
        try {
            Locale.forLanguageTag(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void defaults(Locale l) {
        Locale o = Locale.getDefault();
        Locale d = Locale.getDefault(Locale.Category.DISPLAY);
        Locale.setDefault(Locale.Category.FORMAT, l);
        Locale f = Locale.getDefault(Locale.Category.FORMAT);
        Locale e = Locale.getDefault(Locale.Category.DISPLAY);
        Locale.setDefault(o);
        Locale g = Locale.getDefault(Locale.Category.FORMAT);
        //@ check f == l && d == e && g == o;
    }

    public static void categoryNull() {
        try {
            Locale.getDefault(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void setNull() {
        try {
            Locale.setDefault(Locale.Category.FORMAT, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void extensions(Locale l) {
        boolean b = l.hasExtensions();
        Locale s = l.stripExtensions();
        boolean c = s.hasExtensions();
        /*@ nullable */ String x = l.getExtension('u');
        /*@ nullable */ String y = l.getUnicodeLocaleType("ca");
        Set<String> k = l.getUnicodeLocaleKeys();
        //@ check !c && (!b ==> s == l && x == null && y == null && k.isEmpty());
    }

    public static void badKey(Locale l) {
        try {
            l.getExtension('-');
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badType(Locale l) {
        try {
            l.getUnicodeLocaleType("abc");
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void typeNull(Locale l) {
        try {
            l.getUnicodeLocaleType(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void names(Locale l) {
        String a = l.getScript();
        String b = l.getDisplayScript();
        String c = l.getDisplayScript(l);
        //@ check a != null && b != null && c != null;
    }

    public static void displayNull(Locale l) {
        try {
            l.getDisplayScript(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void caseFold() {
        try {
            String s = Locale.caseFoldLanguageTag("EN-us");
            int n = s.length();
            //@ check n == 5;
        } catch (IllformedLocaleException e) {
        }
    }

    public static void caseFoldNull() {
        try {
            Locale.caseFoldLanguageTag(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void countries() {
        Set<String> s = Locale.getISOCountries(Locale.IsoCountryCode.PART1_ALPHA2);
        Object a = Locale.availableLocales();
        Object b = Locale.availableLocales();
        //@ check s != null && a != b;
    }

    public static void build(Locale l) {
        try {
            Locale.Builder b = new Locale.Builder();
            Locale.Builder c = b.setLocale(l).setLanguage("en").setScript(null).setRegion("US").setVariant(null).setExtension('x', "abc").clearExtensions();
            //@ check b == c;
            Locale r = b.setUnicodeLocaleKeyword("ca", "buddhist").addUnicodeLocaleAttribute("abc").removeUnicodeLocaleAttribute("abc").build();
            //@ check r != null;
            c = b.clear();
            //@ check b == c;
        } catch (IllformedLocaleException e) {
        }
    }

    public static void builderNull() {
        Locale.Builder b = new Locale.Builder();
        try {
            b.setLocale(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void keyNull() {
        Locale.Builder b = new Locale.Builder();
        try {
            b.setUnicodeLocaleKeyword(null, "a");
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void attributeNull() {
        Locale.Builder b = new Locale.Builder();
        try {
            b.addUnicodeLocaleAttribute(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void range() {
        try {
            Locale.LanguageRange r = new Locale.LanguageRange("en");
            double w = r.getWeight();
            Locale.LanguageRange q = new Locale.LanguageRange("en", 0.5);
            double v = q.getWeight();
            String s = q.getRange();
            boolean b = r.equals(r);
            //@ check w == 1.0 && v == 0.5 && s != null && b;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void rangeNull() {
        try {
            new Locale.LanguageRange(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void badWeight() {
        try {
            new Locale.LanguageRange("en", 1.5);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void parseNull() {
        try {
            Locale.LanguageRange.parse(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void match() {
        try {
            List<Locale.LanguageRange> p = Locale.LanguageRange.parse("en-US,de;q=0.5");
            List<Locale> c = List.of(Locale.US);
            List<Locale> a = Locale.filter(p, c);
            List<Locale> b = Locale.filter(p, c, Locale.FilteringMode.EXTENDED_FILTERING);
            /*@ nullable */ Locale l = Locale.lookup(p, c);
            //@ check a != b;
            List<String> d = Locale.filterTags(p, List.of("en"));
            /*@ nullable */ String s = Locale.lookupTag(p, List.of("en"));
            //@ check d != null;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void lookupNull() {
        try {
            Locale.lookup(null, List.of(Locale.US));
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
