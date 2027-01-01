import java.lang.reflect.*;
import java.util.*;

public class TestClassFileFormatVersion {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(ClassFileFormatVersion.RELEASE_17);
        fromMajor(50);
        fromSmallMajor();
        fromLargeMajor();
        ofVersion(Runtime.version());
        nullVersion(null);
        System.out.println("DONE");
    }

    public static void query(ClassFileFormatVersion v) {
        int a = v.major();
        /*@ nullable */ Runtime.Version r = v.runtimeVersion();
        ClassFileFormatVersion l = ClassFileFormatVersion.latest();
        int b = l.major();
        //@ check 45 <= a <= 65;
        //@ check v == ClassFileFormatVersion.RELEASE_17 ==> a == 61 && r != null;
    }

    public static void fromMajor(int n) {
        //@ assume 45 <= n <= 65;
        ClassFileFormatVersion v = ClassFileFormatVersion.fromMajor(n);
        int k = v.major();
        //@ check k == n;
    }

    public static void fromSmallMajor() {
        try {
            ClassFileFormatVersion.fromMajor(44);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void fromLargeMajor() {
        try {
            ClassFileFormatVersion.fromMajor(66);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void ofVersion(Runtime.Version r) {
        //@ assume r.feature() == 21;
        ClassFileFormatVersion v = ClassFileFormatVersion.valueOf(r);
        int n = v.ordinal();
        //@ check n == 21;
    }

    public static void nullVersion(/*@ nullable */ Runtime.Version z) {
        //@ assume z == null;
        try {
            ClassFileFormatVersion.valueOf(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
