import java.lang.*;
import java.util.*;

public class TestRuntimeVersion {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        parts(Runtime.version());
        compare(Runtime.version());
        parse();
        parseNull(null);
        System.out.println("DONE");
    }

    public static void parts(Runtime.Version v) {
        int a = v.feature();
        int b = v.major();
        int c = v.interim();
        int d = v.minor();
        int e = v.update();
        int f = v.security();
        int g = v.patch();
        int n = v.version().size();
        //@ check a == b && c == d && e == f && g >= 0 && n >= 1;
    }

    public static void compare(Runtime.Version v) {
        boolean a = v.equals(v);
        boolean b = v.equalsIgnoreOptional(v);
        int c = v.compareTo(v);
        int d = v.compareToIgnoreOptional(v);
        boolean e = v.equals("x");
        int h = v.hashCode();
        Object o = v.pre();
        Object p = v.build();
        Object q = v.optional();
        String s = v.toString();
        //@ check a && b && c == 0 && d == 0 && !e;
    }

    public static void parse() {
        try {
            Runtime.Version v = Runtime.Version.parse("21.0.1");
            int f = v.feature();
            //@ check f >= 0;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void parseNull(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            Runtime.Version.parse(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }
}
