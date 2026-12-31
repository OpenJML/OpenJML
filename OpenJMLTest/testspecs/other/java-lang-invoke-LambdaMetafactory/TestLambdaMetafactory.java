import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestLambdaMetafactory {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create(sample());
        createAlt(sample());
        nullName(sample(), null);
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

    public static void create(MethodHandle m) {
        try {
            CallSite c = LambdaMetafactory.metafactory(MethodHandles.lookup(), "applyAsInt", MethodType.methodType(java.util.function.ToIntFunction.class), MethodType.methodType(int.class, Object.class), m, MethodType.methodType(int.class, String.class));
            //@ check c != null && LambdaMetafactory.FLAG_BRIDGES == 4;
        } catch (LambdaConversionException e) {
        }
    }

    public static void createAlt(MethodHandle m) {
        try {
            CallSite c = LambdaMetafactory.altMetafactory(MethodHandles.lookup(), "applyAsInt", MethodType.methodType(java.util.function.ToIntFunction.class), MethodType.methodType(int.class, Object.class), m, MethodType.methodType(int.class, String.class), 0);
            //@ check c != null;
        } catch (LambdaConversionException | IllegalArgumentException | NullPointerException e) {
        }
    }

    public static void nullName(MethodHandle m, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            LambdaMetafactory.metafactory(MethodHandles.lookup(), z, MethodType.methodType(java.util.function.ToIntFunction.class), MethodType.methodType(int.class, Object.class), m, MethodType.methodType(int.class, String.class));
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (LambdaConversionException e) {
        }
    }
}
