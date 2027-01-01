import java.util.regex.*;
import java.util.*;

public class TestMatchResult {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        get(sample());
        badGroup(sample());
        nullName(sample());
        System.out.println("DONE");
    }

    static MatchResult sample() {
        Matcher m = Pattern.compile("a(b)?").matcher("xab");
        m.find();
        return m.toMatchResult();
    }

    public static void get(MatchResult r) {
        //-RAC@ assume r._hasMatch;
        int i = r.start();
        int j = r.end();
        int n = r.groupCount();
        int k = r.start(0);
        /*@ nullable */ String s = r.group(0);
        //@ check i <= j && n >= 0 && k == i && s != null;
    }

    public static void badGroup(MatchResult r) {
        //-RAC@ assume r._hasMatch;
        try {
            r.end(-1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void nullName(MatchResult r) {
        //-RAC@ assume r._hasMatch;
        try {
            r.group(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
