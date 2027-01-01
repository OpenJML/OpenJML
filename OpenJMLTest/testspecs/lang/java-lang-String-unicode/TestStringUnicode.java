import java.lang.*;
import java.util.*;
import java.util.function.*;
import java.util.stream.*;
import java.lang.invoke.*;

public class TestStringUnicode {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        ofCodePoints(new int[]{65, 66});
        ofBadRange(new int[]{65});
        ofNull(null);
        ofBytes(new byte[]{65, 66});
        ofBytesBadRange(new byte[]{65});
        ofBuilder(new StringBuilder("abc"));
        codePoint("abc", 1);
        codePointBefore("abc", 1);
        codePointOut("abc");
        codePointBeforeOut("abc");
        count("abc");
        countOut("abc");
        offset("abc");
        contents("abc", new StringBuilder("abc"));
        streams("abc");
        constants("abc");
        System.out.println("DONE");
    }

    public static void ofCodePoints(int[] a) {
        //@ assume a.length < 1000;
        try {
            String s = new String(a, 0, a.length);
            int n = s.length();
            //@ check a.length <= n <= 2 * a.length;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void ofBadRange(int[] a) {
        //@ assume a.length < 1000;
        try {
            new String(a, 0, a.length + 1);
            //@ unreachable;
        } catch (StringIndexOutOfBoundsException e) {
        } catch (IllegalArgumentException e) {
        }
    }

    public static void ofNull(int /*@ nullable */ [] a) {
        //@ assume a == null;
        try {
            new String(a, 0, 0);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }

    public static void ofBytes(byte[] b) {
        String s = new String(b);
        String r = new String(b, 0, b.length);
        int n = s.length();
        int m = r.length();
        //@ check n <= b.length && m <= b.length;
    }

    public static void ofBytesBadRange(byte[] b) {
        try {
            new String(b, 1, b.length);
            //@ unreachable;
        } catch (StringIndexOutOfBoundsException e) {
        }
    }

    public static void ofBuilder(StringBuilder b) {
        String s = new String(b);
        int n = b.length();
        //@ check s.length() == n;
    }

    public static void codePoint(String s, int i) {
        //@ assume 0 <= i < s.length();
        //@ assume !Character.isHighSurrogate(s.charAt(i));
        int c = s.codePointAt(i);
        //@ check c == s.charAt(i);
    }

    public static void codePointBefore(String s, int i) {
        //@ assume 0 < i <= s.length();
        //@ assume !Character.isLowSurrogate(s.charAt(i - 1));
        int c = s.codePointBefore(i);
        //@ check c == s.charAt(i - 1);
    }

    public static void codePointOut(String s) {
        //@ assume s.length() < 100;
        try {
            s.codePointAt(s.length());
            //@ unreachable;
        } catch (StringIndexOutOfBoundsException e) {
        }
    }

    public static void codePointBeforeOut(String s) {
        try {
            s.codePointBefore(0);
            //@ unreachable;
        } catch (StringIndexOutOfBoundsException e) {
        }
    }

    public static void count(String s) {
        int n = s.codePointCount(0, s.length());
        //@ check 0 <= n <= s.length();
    }

    public static void countOut(String s) {
        //@ assume s.length() < 100;
        try {
            s.codePointCount(0, s.length() + 1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void offset(String s) {
        //@ assume s.length() > 0;
        try {
            int n = s.offsetByCodePoints(0, 1);
            //@ check 1 <= n <= s.length();
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void contents(String s, StringBuilder b) {
        boolean r = s.contentEquals((CharSequence)b);
        //@ check r ==> s.length() == b.length();
    }

    public static void streams(String s) {
        long n = s.chars().count();
        long m = s.codePoints().count();
        //@ check n == s.length() && m <= n;
    }

    public static void constants(String s) {
        boolean p = s.describeConstable().isPresent();
        String r = s.resolveConstantDesc(MethodHandles.lookup());
        //@ check p && r == s;
    }
}
