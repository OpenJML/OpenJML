import java.lang.*;
import java.util.*;

public class TestEnum {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        ordinals();
        equality(Color.RED, Color.BLUE);
        equalsNull(Color.RED);
        compare();
        names(Color.RED);
        declaringClass(Color.RED);
        describe(Color.RED);
        hashes(Color.RED);
        System.out.println("DONE");
    }

    enum Color { RED, GREEN, BLUE }

    public static void ordinals() {
        int a = Color.RED.ordinal();
        int b = Color.BLUE.ordinal();
        //@ check a == 0 && b == 2;
    }

    public static void equality(Color a, Color b) {
        boolean c = a.equals(b);
        //@ check c == (a == b);
    }

    public static void equalsNull(Color a) {
        boolean c = a.equals(null);
        //@ check !c;
    }

    public static void compare() {
        int a = Color.RED.compareTo(Color.BLUE);
        int b = Color.BLUE.compareTo(Color.BLUE);
        //@ check a < 0 && b == 0;
    }

    public static void names(Color a) {
        String s = a.toString();
        //@ check s == a.name();
    }

    public static void declaringClass(Color a) {
        Class<Color> c = a.getDeclaringClass();
        //@ check c != null;
    }

    public static void describe(Color a) {
        Optional<?> d = a.describeConstable();
        //@ check d != null;
    }

    public static void hashes(Color a) {
        int h = a.hashCode();
        int k = a.hashCode();
        //@ check h == k;
    }
}
