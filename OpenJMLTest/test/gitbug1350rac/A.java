// #1350: RAC reported the permutation postconditions of Arrays.sort as false
import java.util.Arrays;

public class A {
    public static void main(String... args) {
        int[] i = {3, 1, 2};
        Arrays.sort(i);
        System.out.println(Arrays.toString(i));
        i = new int[]{4, 3, 1, 2, 0};
        Arrays.sort(i, 1, 4);
        System.out.println(Arrays.toString(i));
        long[] l = {3, 1, 2};
        Arrays.sort(l);
        Arrays.sort(l, 0, 3);
        System.out.println(Arrays.toString(l));
        short[] s = {3, 1, 2};
        Arrays.sort(s);
        Arrays.sort(s, 0, 3);
        System.out.println(Arrays.toString(s));
        char[] c = {'c', 'a', 'b'};
        Arrays.sort(c);
        Arrays.sort(c, 0, 3);
        System.out.println(Arrays.toString(c));
        byte[] b = {3, 1, 2};
        Arrays.sort(b);
        Arrays.sort(b, 0, 3);
        System.out.println(Arrays.toString(b));
        double[] d = {3, Double.NaN, 2};
        Arrays.sort(d);
        Arrays.sort(d, 0, 3);
        System.out.println(Arrays.toString(d));
    }
}
