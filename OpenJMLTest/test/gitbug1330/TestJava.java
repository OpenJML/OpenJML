// Calendar.set(y,m,d...), Collections.sort and Matcher.replaceAll/replaceFirst change state, so they are not pure (#1330)
import java.util.*;
import java.util.regex.Matcher;

public class TestJava {

    public static void calendarSet(Calendar c) {
        int y = c.get(Calendar.YEAR);
        c.set(2000, 0, 1);
        int z = c.get(Calendar.YEAR); //@ check z == y; // ERROR
    }

    public static void calendarSet5(Calendar c) {
        int y = c.get(Calendar.YEAR);
        c.set(2000, 0, 1, 12, 30);
        int z = c.get(Calendar.YEAR); //@ check z == y; // ERROR
    }

    public static void calendarSet6(Calendar c) {
        int y = c.get(Calendar.YEAR);
        c.set(2000, 0, 1, 12, 30, 15);
        int z = c.get(Calendar.YEAR); //@ check z == y; // ERROR
    }

    //@ requires l.size() > 0;
    public static void sort(List<Integer> l) {
        Integer x = l.get(0);
        int n = l.size();
        Collections.sort(l);
        //@ check l.size() == n; // OK: sorting keeps the size
        //@ check l.get(0) == x; // ERROR
    }

    //@ pure
    public static String replaceAll(Matcher m) {
        return m.replaceAll("x"); // ERROR: changes m
    }

    //@ pure
    public static String replaceFirst(Matcher m) {
        return m.replaceFirst("x"); // ERROR: changes m
    }
}
