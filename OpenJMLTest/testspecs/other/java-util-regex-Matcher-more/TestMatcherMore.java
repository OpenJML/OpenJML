import java.util.regex.*;
import java.util.*;

public class TestMatcherMore {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        make(p1());
        startNoMatch(p1());
        endNoMatch(p1());
        groupNoMatch(p1());
        appendNoMatch(p1());
        startNoMatchGroup(p1());
        find(p1());
        badGroup(p1());
        badStart(p1());
        groupNull(p1());
        matches(p1());
        findNegative(p1().matcher("xaby"));
        findTooFar(p1());
        findFrom(p1());
        region(p1());
        badRegion(p1());
        regionTooLong(p1());
        resetNull(p1().matcher("xaby"));
        bounds(p1().matcher("xaby"));
        usePattern(p1().matcher("xaby"), Pattern.compile("y"));
        useNull(p1().matcher("xaby"));
        snapshot(p1());
        replace(p1().matcher("xaby"));
        replaceAllNull(p1().matcher("xaby"));
        replaceAllNullFunction(p1().matcher("xaby"));
        replaceFirstNull(p1().matcher("xaby"));
        replaceFirstNullFunction(p1().matcher("xaby"));
        append(p1().matcher("xaby"));
        appendNull(p1().matcher("xaby"));
        quoteNull();
        System.out.println("DONE");
    }

    static Pattern p1() {
        return Pattern.compile("a(b)?(z)?");
    }

    public static void make(Pattern p) {
        Matcher m = p.matcher("xaby");
        Pattern q = m.pattern();
        int a = m.regionStart();
        int b = m.regionEnd();
        boolean c = m.hasAnchoringBounds();
        boolean d = m.hasTransparentBounds();
        //@ check q == p && a == 0 && b == 4;
        //-RAC@ check c && !d;
    }

    public static void startNoMatch(Pattern p) {
        Matcher m = p.matcher("xaby");
        try {
            m.start();
            //@ unreachable;
        } catch (IllegalStateException e) {
        }
    }

    public static void endNoMatch(Pattern p) {
        Matcher m = p.matcher("xaby");
        try {
            m.end();
            //@ unreachable;
        } catch (IllegalStateException e) {
        }
    }

    public static void groupNoMatch(Pattern p) {
        Matcher m = p.matcher("xaby");
        try {
            m.group();
            //@ unreachable;
        } catch (IllegalStateException e) {
        }
    }

    public static void appendNoMatch(Pattern p) {
        Matcher m = p.matcher("xaby");
        try {
            m.appendReplacement(new StringBuilder(), "a");
            //@ unreachable;
        } catch (IllegalStateException e) {
        }
    }

    public static void startNoMatchGroup(Pattern p) {
        Matcher m = p.matcher("xaby");
        try {
            m.start(0);
            //@ unreachable;
        } catch (IllegalStateException e) {
        }
    }

    public static void find(Pattern p) {
        Matcher m = p.matcher("xaby");
        if (m.find()) {
            int i = m.start();
            int j = m.end();
            String s = m.group();
            int n = m.groupCount();
            /*@ nullable */ String g = m.group(n);
            int k = m.start(n);
            //@ check 0 <= i && i <= j && k >= -1 && n >= 0;
            //-RAC@ check s.length() == j - i;
        }
    }

    public static void badGroup(Pattern p) {
        Matcher m = p.matcher("ab");
        if (!m.find()) return;
        try {
            m.group(-1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void badStart(Pattern p) {
        Matcher m = p.matcher("ab");
        if (!m.find()) return;
        int g = m.groupCount();
        //@ assume g < 100;
        try {
            m.start(g + 1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void groupNull(Pattern p) {
        Matcher m = p.matcher("ab");
        if (!m.find()) return;
        try {
            m.group(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void matches(Pattern p) {
        Matcher m = p.matcher("ab");
        if (m.matches()) {
            int i = m.start();
            int j = m.end();
            //@ check i == 0 && j == 2;
        }
        if (m.lookingAt()) {
            int i = m.start();
            //@ check i == 0;
        }
    }

    public static void findNegative(Matcher m) {
        try {
            m.find(-1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void findTooFar(Pattern p) {
        Matcher m = p.matcher("xaby");
        try {
            m.find(5);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void findFrom(Pattern p) {
        Matcher m = p.matcher("xaby");
        if (m.find(1)) {
            int i = m.start();
            //@ check i >= 1;
        }
    }

    public static void region(Pattern p) {
        Matcher m = p.matcher("xaby");
        m.region(1, 3);
        int a = m.regionStart();
        int b = m.regionEnd();
        //@ check a == 1 && b == 3;
        m.reset();
        a = m.regionStart();
        b = m.regionEnd();
        //@ check a == 0 && b == 4;
        m.reset("abc");
        b = m.regionEnd();
        //@ check b == 3;
    }

    public static void badRegion(Pattern p) {
        Matcher m = p.matcher("xaby");
        try {
            m.region(3, 2);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void regionTooLong(Pattern p) {
        Matcher m = p.matcher("xaby");
        try {
            m.region(0, 5);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void resetNull(Matcher m) {
        try {
            m.reset(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void bounds(Matcher m) {
        m.useTransparentBounds(true).useAnchoringBounds(false);
        boolean a = m.hasTransparentBounds();
        boolean b = m.hasAnchoringBounds();
        //@ check a && !b;
    }

    public static void usePattern(Matcher m, Pattern q) {
        Matcher r = m.usePattern(q);
        Pattern s = m.pattern();
        //@ check r == m && s == q;
    }

    public static void useNull(Matcher m) {
        try {
            m.usePattern(null);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void snapshot(Pattern p) {
        Matcher m = p.matcher("xaby");
        MatchResult r = m.toMatchResult();
        //-RAC@ check !r._hasMatch;
        Object n = m.namedGroups();
        boolean h = m.hasMatch();
        boolean i = m.hitEnd();
        boolean j = m.requireEnd();
        //@ check n != null;
        //-RAC@ check !h;
    }

    public static void replace(Matcher m) {
        try {
            String a = m.replaceAll("z");
            String b = m.replaceFirst("$0");
            //@ check a != null && b != null;
        } catch (IllegalArgumentException | IndexOutOfBoundsException e) {
        }
    }

    public static void replaceAllNull(Matcher m) {
        try {
            m.replaceAll((String)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void replaceAllNullFunction(Matcher m) {
        try {
            m.replaceAll((java.util.function.Function<MatchResult, String>)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void replaceFirstNull(Matcher m) {
        try {
            m.replaceFirst((String)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void replaceFirstNullFunction(Matcher m) {
        try {
            m.replaceFirst((java.util.function.Function<MatchResult, String>)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void append(Matcher m) {
        StringBuilder b = new StringBuilder();
        StringBuilder c = m.appendTail(b);
        String q = Matcher.quoteReplacement("$");
        Object r = m.results();
        //@ check b == c && q.length() >= 1;
    }

    public static void appendNull(Matcher m) {
        try {
            m.appendTail((StringBuilder)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void quoteNull() {
        try {
            Matcher.quoteReplacement(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
