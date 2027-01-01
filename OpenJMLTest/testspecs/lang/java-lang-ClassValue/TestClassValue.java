import java.lang.*;
import java.util.*;

public class TestClassValue {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        get(sample());
        nullClass(sample(), null);
        System.out.println("DONE");
    }

    static class Name extends ClassValue<String> {
        //@ public normal_behavior
        //@ pure
        public Name() { }
        protected String computeValue(Class<?> c) { return "x"; }
    }
    static ClassValue<String> sample() {
        return new Name();
    }

    public static void get(ClassValue<String> v) {
        try {
            /*@ nullable */ String s = v.get(String.class);
            v.remove(String.class);
            boolean b = s == null || s.length() >= 0;
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void nullClass(ClassValue<String> v, /*@ nullable */ Class<?> c) {
        //@ assume c == null;
        try {
            v.remove(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
