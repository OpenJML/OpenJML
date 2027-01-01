import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestMethodHandleProxies {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        wrap(sample());
        unwrap("a");
        notWrapper();
        noType();
        nullTarget(null);
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc
    static MethodHandle sample() {
        try {
            return MethodHandles.lookup().findVirtual(String.class, "length", MethodType.methodType(int.class));
        } catch (Throwable e) {
            throw new RuntimeException(e);
        }
    }

    public static void wrap(MethodHandle m) {
        try {
            java.util.function.ToIntFunction<?> f = MethodHandleProxies.asInterfaceInstance(java.util.function.ToIntFunction.class, m);
            boolean b = MethodHandleProxies.isWrapperInstance(null);
            //@ check f != null && !b;
        } catch (IllegalArgumentException | WrongMethodTypeException e) {
        }
    }

    public static void unwrap(Object o) {
        if (MethodHandleProxies.isWrapperInstance(o)) {
            MethodHandle m = MethodHandleProxies.wrapperInstanceTarget(o);
            Class<?> c = MethodHandleProxies.wrapperInstanceType(o);
            //@ check m != null && c != null;
        }
    }

    public static void notWrapper() {
        try {
            MethodHandleProxies.wrapperInstanceTarget(null);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void noType() {
        try {
            MethodHandleProxies.wrapperInstanceType(null);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullTarget(/*@ nullable */ MethodHandle z) {
        //@ assume z == null;
        try {
            MethodHandleProxies.asInterfaceInstance(Runnable.class, z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException | WrongMethodTypeException e) {
        }
    }
}
