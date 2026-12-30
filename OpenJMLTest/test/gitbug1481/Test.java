import java.util.List;

// \nonnullelements of arrays whose element type is parameterized was an internal error in RAC
public class Test {

    //@ requires \nonnullelements(a);
    public static int lists(List<String> /*@ nullable */ [] a) { return a.length; }

    //@ requires \nonnullelements(a);
    public static int nested(List<String> /*@ nullable */ [][] a) { return a.length; }

    //@ requires \nonnullelements(a);
    public static int varargs(String s, Comparable<?>... a) { return a.length; }

    @SuppressWarnings("unchecked")
    public static void main(String... args) {
        List<String> x = List.of("x");
        System.out.println(lists(new List[]{ x, x }));
        System.out.println(nested(new List[][]{ { x }, { } }));
        System.out.println(varargs("a") + varargs("a", 1, "b"));
        System.out.println("NULL ELEMENTS");
        lists(new /*@ nullable */ List[]{ x, null });
        nested(new /*@ nullable */ List[][]{ { x, null } });
    }
}
