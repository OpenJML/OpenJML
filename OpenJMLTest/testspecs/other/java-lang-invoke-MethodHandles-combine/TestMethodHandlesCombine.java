import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestMethodHandlesCombine {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        arguments(sample());
        convert(sample());
        match(sample());
        filter(sample());
        fold(sample());
        choose(sample());
        protect(sample());
        finish(sample());
        table(MethodHandles.identity(int.class));
        loops();
        iterate();
        nullTarget(null);
        nullFilter(sample(), null);
        nullBody(null);
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc
    static MethodHandle sample() {
        try {
            return MethodHandles.lookup().findVirtual(String.class, "concat", MethodType.methodType(String.class, String.class));
        } catch (Throwable e) {
            throw new RuntimeException(e);
        }
    }

    public static void arguments(MethodHandle m) {
        //@ assume m.type().parameterCount() == 2;
        try {
            MethodHandle a = MethodHandles.insertArguments(m, 0, "x");
            MethodHandle b = MethodHandles.dropArguments(m, 0, int.class, int.class);
            MethodHandle c = MethodHandles.dropArguments(m, 0, List.of(int.class));
            MethodHandle d = MethodHandles.dropReturn(m);
            //@ check a.type().parameterCount() == 1 && b.type().parameterCount() == 4 && c.type().parameterCount() == 3 && d.type().returnType() == void.class;
        } catch (IllegalArgumentException | ClassCastException | NullPointerException e) {
        }
    }

    public static void convert(MethodHandle m) {
        //@ assume m.type().parameterCount() == 2;
        try {
            MethodHandle a = MethodHandles.explicitCastArguments(m, MethodType.methodType(String.class, String.class, String.class));
            MethodHandle b = MethodHandles.permuteArguments(m, MethodType.methodType(String.class, String.class, String.class), 1, 0);
            //@ check a != null && b != null;
        } catch (IllegalArgumentException | WrongMethodTypeException e) {
        }
    }

    public static void match(MethodHandle m) {
        //@ assume m.type().parameterCount() == 2;
        try {
            MethodHandle a = MethodHandles.dropArgumentsToMatch(m, 0, List.of(String.class, String.class), 0);
            //@ check a.type().returnType() == m.type().returnType();
        } catch (IllegalArgumentException | NullPointerException e) {
        }
    }

    public static void filter(MethodHandle m) {
        //@ assume m.type().parameterCount() == 2;
        try {
            MethodHandle i = MethodHandles.identity(String.class);
            MethodHandle a = MethodHandles.filterArguments(m, 0, i);
            MethodHandle b = MethodHandles.filterReturnValue(m, i);
            MethodHandle c = MethodHandles.collectArguments(m, 0, i);
            //@ check a.type().parameterCount() == 2 && b.type().returnType() == String.class && c.type().returnType() == m.type().returnType();
        } catch (IllegalArgumentException e) {
        }
    }

    public static void fold(MethodHandle m) {
        //@ assume m.type().parameterCount() == 2;
        try {
            MethodHandle i = MethodHandles.identity(String.class);
            MethodHandle a = MethodHandles.foldArguments(m, i);
            MethodHandle b = MethodHandles.foldArguments(m, 0, i);
            //@ check a.type().returnType() == m.type().returnType() && b != null;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void choose(MethodHandle m) {
        //@ assume m.type().parameterCount() == 2;
        try {
            MethodHandle i = MethodHandles.constant(boolean.class, true);
            MethodHandle a = MethodHandles.guardWithTest(i, m, m);
            //@ check a.type().parameterCount() == 2;
        } catch (IllegalArgumentException | ClassCastException e) {
        }
    }

    public static void protect(MethodHandle m) {
        //@ assume m.type().parameterCount() == 2;
        try {
            MethodHandle h = MethodHandles.empty(MethodType.methodType(String.class, RuntimeException.class));
            MethodHandle a = MethodHandles.catchException(m, RuntimeException.class, h);
            //@ check a.type().parameterCount() == 2;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void finish(MethodHandle m) {
        //@ assume m.type().parameterCount() == 2;
        try {
            MethodHandle h = MethodHandles.empty(MethodType.methodType(String.class, Throwable.class, String.class));
            MethodHandle a = MethodHandles.tryFinally(m, h);
            //@ check a.type().parameterCount() == 2;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void table(MethodHandle m) {
        try {
            MethodHandle a = MethodHandles.tableSwitch(m, m, m);
            //@ check a.type().parameterCount() == m.type().parameterCount();
        } catch (IllegalArgumentException | NullPointerException e) {
        }
    }

    public static void loops() {
        try {
            MethodHandle c = MethodHandles.constant(int.class, 3);
            MethodHandle b = MethodHandles.empty(MethodType.methodType(void.class, int.class));
            MethodHandle p = MethodHandles.constant(boolean.class, false);
            MethodHandle e = MethodHandles.empty(MethodType.methodType(void.class));
            MethodHandle x = MethodHandles.whileLoop(null, p, e);
            MethodHandle y = MethodHandles.doWhileLoop(null, e, p);
            MethodHandle z = MethodHandles.countedLoop(c, null, b);
            MethodHandle w = MethodHandles.countedLoop(c, c, null, b);
            //@ check x != null && y != null && z != null && w != null;
        } catch (IllegalArgumentException | NullPointerException | ClassCastException e) {
        }
    }

    public static void iterate() {
        try {
            MethodHandle b = MethodHandles.empty(MethodType.methodType(void.class, Object.class, List.class));
            MethodHandle a = MethodHandles.iteratedLoop(null, null, b);
            MethodHandle d = MethodHandles.loop(new /*@ nullable */ MethodHandle[]{null, null, MethodHandles.constant(boolean.class, false), MethodHandles.empty(MethodType.methodType(void.class))});
            //@ check a != null && d != null;
        } catch (IllegalArgumentException | NullPointerException | ClassCastException e) {
        }
    }

    public static void nullTarget(/*@ nullable */ MethodHandle z) {
        //@ assume z == null;
        try {
            MethodHandles.dropReturn(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullFilter(MethodHandle m, /*@ nullable */ MethodHandle z) {
        //@ assume z == null;
        try {
            MethodHandles.filterReturnValue(m, z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullBody(/*@ nullable */ MethodHandle z) {
        //@ assume z == null;
        try {
            MethodHandles.iteratedLoop(null, null, z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }
}
