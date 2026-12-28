// #1360: RAC reported the preconditions of these legal calls as false
import java.util.*;
import java.util.stream.IntStream;

public class A {
    public static void main(String... args) {
        System.out.println(IntStream.range(5, 3).count() + " " + IntStream.rangeClosed(5, 3).count());
        System.out.println(IntStream.range(3, 5).count() + " " + IntStream.rangeClosed(3, 5).count());
        System.out.println(Math.abs(Math.copySign(-2.0, Double.NaN)) + " " + Math.copySign(Double.NaN, 1.0));
        System.out.println(Math.cbrt(-8.0) + " " + (Math.cbrt(1.0E305) > 0) + " " + (Math.cbrt(-1.0E305) < 0));
        System.out.println(Arrays.toString((int[]) null) + " " + Arrays.toString((Object[]) null) + " " + Arrays.deepToString(null));
        System.out.println(Arrays.hashCode((int[]) null) + " " + Arrays.hashCode((Object[]) null));
        List<String> list = new ArrayList<>(List.of("b", "a"));
        list.sort(null);
        System.out.println(list);
        list.add(0, "c");
        Collections.sort(list, null);
        System.out.println(list + " " + Collections.frequency(list, "a") + " " + Collections.frequency(list, null));
        System.out.println(new TreeSet<String>((Comparator<String>) null).size() + " " + new TreeMap<String,String>((Comparator<String>) null).size());
        System.out.println(new TreeMap<String,String>(Map.of("a", "b")));
    }
}
