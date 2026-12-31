import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestMethodHandles {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        arrays(int[].class);
        notArray(int.class);
        views(int[].class);
        values();
        constant();
        voidConstant();
        voidIdentity();
        invokers(MethodType.methodType(int.class, String.class));
        varInvokers(MethodType.methodType(int.class, String.class));
        badSpread(MethodType.methodType(int.class));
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

    public static void arrays(Class<?> k) {
        //@ assume k.isArray();
        MethodHandle a = MethodHandles.arrayConstructor(k);
        MethodHandle b = MethodHandles.arrayLength(k);
        MethodHandle c = MethodHandles.arrayElementGetter(k);
        MethodHandle d = MethodHandles.arrayElementSetter(k);
        VarHandle v = MethodHandles.arrayElementVarHandle(k);
        //@ check b.type().returnType() == int.class && c.type().parameterCount() == 2 && d.type().parameterCount() == 3 && a.type().parameterCount() == 1 && v.varType() == k.getComponentType();
    }

    public static void notArray(Class<?> k) {
        //@ assume !k.isArray();
        try {
            MethodHandles.arrayLength(k);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void views(Class<?> k) {
        //@ assume k.isArray();
        try {
            VarHandle a = MethodHandles.byteArrayViewVarHandle(k, java.nio.ByteOrder.BIG_ENDIAN);
            VarHandle b = MethodHandles.byteBufferViewVarHandle(k, java.nio.ByteOrder.BIG_ENDIAN);
            //@ check a.varType() == b.varType();
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void values() {
        MethodHandle b = MethodHandles.identity(int.class);
        MethodHandle c = MethodHandles.zero(int.class);
        MethodHandle e = MethodHandles.throwException(int.class, RuntimeException.class);
        //@ check b.type().parameterCount() == 1 && c.type().parameterCount() == 0 && c.type().returnType() == int.class && e.type().parameterCount() == 1;
    }

    public static void constant() {
        try {
            MethodHandle a = MethodHandles.constant(String.class, "a");
            //@ check a.type().returnType() == String.class && a.type().parameterCount() == 0;
        } catch (ClassCastException e) {
        }
    }

    public static void voidConstant() {
        try {
            MethodHandles.constant(void.class, "x");
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        } catch (ClassCastException e) {
        }
    }

    public static void voidIdentity() {
        try {
            MethodHandles.identity(void.class);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void invokers(MethodType y) {
        //@ assume y.parameterCount() == 1;
        try {
            MethodHandle a = MethodHandles.exactInvoker(y);
            MethodHandle b = MethodHandles.invoker(y);
            MethodHandle c = MethodHandles.spreadInvoker(y, 0);
            MethodHandle d = MethodHandles.empty(y);
            //@ check a.type().parameterCount() == 2 && b.type().parameterCount() == 2 && c.type().parameterCount() == 2 && d.type().parameterCount() == 1;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void varInvokers(MethodType y) {
        //@ assume y.parameterCount() == 1;
        try {
            MethodHandle a = MethodHandles.varHandleExactInvoker(VarHandle.AccessMode.GET, y);
            MethodHandle b = MethodHandles.varHandleInvoker(VarHandle.AccessMode.GET, y);
            //@ check a.type().parameterCount() == 2 && b.type().parameterCount() == 2;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badSpread(MethodType y) {
        try {
            MethodHandles.spreadInvoker(y, -1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }
}
