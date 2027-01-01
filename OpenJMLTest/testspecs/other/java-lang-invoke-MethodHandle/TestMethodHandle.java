import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestMethodHandle {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        invoke(sample());
        invokeExact(sample());
        invokePlain(sample());
        fixed(sample());
        query(sample());
        asType(sample());
        bindTo(sample());
        spread(sample());
        collect(sample());
        varargs(sample());
        nullType(sample(), null);
        nullArray(sample(), null);
        nullArguments(sample(), null);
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
    //@ normal_behavior
    //@   assignable \everything;
    static void other() { }

    public static void invoke(MethodHandle m) {
        try {
            /*@ nullable */ Object a = m.invokeWithArguments("a", "b");
            /*@ nullable */ Object b = m.invokeWithArguments(List.of("a", "b"));
            boolean c = a == null || a != null;
            //@ check c;
        } catch (Throwable e) {
        }
    }

    public static void invokeExact(MethodHandle m) {
        try {
            /*@ nullable */ String s = (String)m.invokeExact("a", "b");
            boolean c = s == null || s != null;
            //@ check c;
        } catch (Throwable e) {
        }
    }

    public static void invokePlain(MethodHandle m) {
        try {
            /*@ nullable */ Object s = m.invoke("a", "b");
            boolean c = s == null || s != null;
            //@ check c;
        } catch (Throwable e) {
        }
    }

    public static void fixed(MethodHandle m) {
        MethodType a = m.type();
        int n = a.parameterCount();
        other();
        MethodType b = m.type();
        int k = b.parameterCount();
        //@ check a == b && n == k;
    }

    public static void query(MethodHandle m) {
        MethodType a = m.type();
        MethodType b = m.type();
        boolean v = m.isVarargsCollector();
        MethodHandle f = m.asFixedArity();
        boolean w = f.isVarargsCollector();
        Object o = m.describeConstable();
        String s = m.toString();
        //@ check a == b && !w && o != null && s != null && f.type().parameterCount() == a.parameterCount();
    }

    public static void asType(MethodHandle m) {
        try {
            MethodType x = MethodType.methodType(Object.class, String.class, String.class);
            MethodHandle a = m.asType(x);
            //@ check a.type().returnType() == Object.class;
        } catch (WrongMethodTypeException e) {
        }
    }

    public static void bindTo(MethodHandle m) {
        //@ assume m.type().parameterCount() == 2;
        try {
            MethodHandle a = m.bindTo("x");
            int n = a.type().parameterCount();
            //@ check n == 1;
        } catch (IllegalArgumentException | ClassCastException e) {
        }
    }

    public static void spread(MethodHandle m) {
        //@ assume m.type().parameterCount() == 2;
        try {
            MethodHandle a = m.asSpreader(String[].class, 1);
            MethodHandle b = m.asSpreader(0, String[].class, 2);
            //@ check a.type().parameterCount() == 2 && b.type().parameterCount() == 1;
        } catch (IllegalArgumentException | WrongMethodTypeException e) {
        }
    }

    public static void collect(MethodHandle m) {
        //@ assume m.type().parameterCount() == 2;
        try {
            MethodHandle b = m.asCollector(String[].class, 2);
            MethodHandle c = m.asCollector(1, String[].class, 1);
            //@ check b.type().parameterCount() == 3 && c.type().parameterCount() == 2;
        } catch (IllegalArgumentException | WrongMethodTypeException e) {
        }
    }

    public static void varargs(MethodHandle m) {
        try {
            MethodHandle b = m.withVarargs(false);
            boolean v = b.isVarargsCollector();
            //@ check !v;
            MethodHandle c = m.asVarargsCollector(String[].class);
            boolean w = c.isVarargsCollector();
            //@ check w;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullType(MethodHandle m, /*@ nullable */ MethodType z) {
        //@ assume z == null;
        try {
            m.asType(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (WrongMethodTypeException e) {
        }
    }

    public static void nullArray(MethodHandle m, /*@ nullable */ Class<?> z) {
        //@ assume z == null;
        try {
            m.asVarargsCollector(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullArguments(MethodHandle m, /*@ nullable */ List<?> z) {
        //@ assume z == null;
        try {
            m.invokeWithArguments(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (Throwable e) {
        }
    }
}
