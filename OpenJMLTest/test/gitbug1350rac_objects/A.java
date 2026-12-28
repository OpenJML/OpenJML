// #1350: RAC of Arrays.sort on object arrays; \typeof of an expression whose type is a type variable
import java.util.Arrays;

public class A {
    //@ requires \typeof(t) == \type(String);
    public static <T> void isString(T t) {
    }

    public static void main(String... args) {
        String[] a = {"c", "a", "b"};
        Arrays.sort(a);
        System.out.println(Arrays.toString(a));
        Arrays.sort(a, (x, y) -> y.compareTo(x));
        System.out.println(Arrays.toString(a));
        Arrays.sort(a, 0, 3);
        System.out.println(Arrays.toString(a));
        Arrays.sort(a, 0, 3, (x, y) -> y.compareTo(x));
        System.out.println(Arrays.toString(a));
        Arrays.sort(a, null);
        System.out.println(Arrays.toString(a));
        isString("s");
        System.out.println("The next precondition is false");
        isString(1);
    }
}
