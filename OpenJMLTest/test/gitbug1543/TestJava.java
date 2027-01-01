import java.lang.invoke.*;

/** Calls of signature-polymorphic methods, for which javac does not collect the arguments into an array */
public class TestJava {

    //@ assignable \everything;
    //@ signals_only RuntimeException;
    public static int primitive(VarHandle v, int[] a) {
        int n = a.length;
        int k = (int)v.get(a, 1);
        //@ check n == a.length;
        return k;
    }

    //@ assignable \everything;
    //@ signals_only RuntimeException;
    public static /*@ nullable */ Object object(VarHandle v, int[] a) {
        return v.getAndAdd(a, 1, 5);
    }

    //@ assignable \everything;
    //@ signals_only RuntimeException;
    public static boolean set(VarHandle v, int[] a) {
        v.set(a, 0, 7);
        return v.compareAndSet(a, 0, 7, 8);
    }

    //@ assignable \everything;
    //@ signals_only Throwable;
    public static void handle(MethodHandle m, MethodHandle z) throws Throwable {
        /*@ nullable */ String s = (String)m.invokeExact("a", "b");
        /*@ nullable */ Object t = m.invoke("c", "d");
        z.invokeExact();
        System.out.println(s + " " + t);
        //@ check s != null; // ERROR in ESC
    }

    //@ skipesc
    public static void main(String... args) throws Throwable {
        VarHandle v = MethodHandles.arrayElementVarHandle(int[].class);
        int[] a = {1, 2};
        System.out.println(primitive(v, a) + " " + object(v, a) + " " + set(v, a) + " " + a[0] + " " + a[1]);
        MethodType c = MethodType.methodType(String.class, String.class);
        handle(MethodHandles.lookup().findVirtual(String.class, "concat", c), MethodHandles.empty(MethodType.methodType(void.class)));
        System.out.println("END");
    }
}
