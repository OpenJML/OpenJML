import java.lang.*;
import java.util.*;
import java.lang.invoke.*;

public class TestIntegerUnsigned {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        text(7);
        parse();
        badRange("12");
        badUnsignedRange("12");
        nullUnsigned(null);
        bits(7);
        constants(7);
        System.out.println("DONE");
    }

    public static void text(int i) {
        //@ assume i >= 0;
        String s = Integer.toUnsignedString(i);
        int n = s.length();
        String r = Integer.toUnsignedString(i, 16);
        //@ check n >= 1;
        //-RAC@ check Integer.parseable(s, 10);
    }

    public static void parse() {
        try {
            int a = Integer.parseUnsignedInt("12");
            int b = Integer.parseUnsignedInt("ff", 16);
            int c = Integer.parseInt("a12b", 1, 3, 10);
            int d = Integer.parseUnsignedInt("a12b", 1, 3, 10);
            boolean x = a == a;
            //@ check x;
        } catch (NumberFormatException e) {
        }
    }

    public static void badRange(String s) {
        //@ assume s.length() < 100;
        try {
            Integer.parseInt(s, 1, s.length() + 1, 10);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        } catch (NumberFormatException e) {
        }
    }

    public static void badUnsignedRange(String s) {
        //@ assume s.length() < 100;
        try {
            Integer.parseUnsignedInt(s, -1, 1, 10);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        } catch (NumberFormatException e) {
        }
    }

    public static void nullUnsigned(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            Integer.parseUnsignedInt(s);
            //@ unreachable;
        } catch (NumberFormatException e) {
        }
    }

    public static void bits(int i) {
        int a = Integer.compress(i, 0);
        int b = Integer.expand(i, -1);
        int d = Integer.compress(0, i);
        //@ check a == 0 && b == i && d == 0;
    }

    public static void constants(Integer i) {
        boolean p = i.describeConstable().isPresent();
        Integer r = i.resolveConstantDesc(MethodHandles.lookup());
        //@ check p && r == i;
    }
}
