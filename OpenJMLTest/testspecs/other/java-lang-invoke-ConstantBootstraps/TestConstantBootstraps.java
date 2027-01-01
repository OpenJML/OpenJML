import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestConstantBootstraps {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        nullConstant();
        nullPrimitive();
        primitive();
        constants();
        invoke(MethodHandles.constant(int.class, 3));
        variables();
        nullName(null);
        System.out.println("DONE");
    }

    public static void nullConstant() {
        /*@ nullable */ Object a = ConstantBootstraps.nullConstant(MethodHandles.lookup(), "_", String.class);
        //@ check a == null;
    }

    public static void nullPrimitive() {
        try {
            ConstantBootstraps.nullConstant(MethodHandles.lookup(), "_", int.class);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void primitive() {
        try {
            Class<?> a = ConstantBootstraps.primitiveClass(MethodHandles.lookup(), "I", Class.class);
            boolean b = a.isPrimitive();
            //@ check b;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void constants() {
        try {
            Thread.State a = ConstantBootstraps.enumConstant(MethodHandles.lookup(), "NEW", Thread.State.class);
            /*@ nullable */ Object b = ConstantBootstraps.getStaticFinal(MethodHandles.lookup(), "TRUE", Boolean.class);
            /*@ nullable */ Object c = ConstantBootstraps.getStaticFinal(MethodHandles.lookup(), "TRUE", Boolean.class, Boolean.class);
            /*@ nullable */ Object d = ConstantBootstraps.explicitCast(MethodHandles.lookup(), "_", String.class, "a");
            //@ check a != null;
        } catch (IllegalArgumentException | ClassCastException e) {
        }
    }

    public static void invoke(MethodHandle m) {
        try {
            /*@ nullable */ Object a = ConstantBootstraps.invoke(MethodHandles.lookup(), "_", int.class, m);
            boolean b = a == null || a != null;
            //@ check b;
        } catch (Throwable e) {
        }
    }

    public static void variables() {
        try {
            VarHandle a = ConstantBootstraps.arrayVarHandle(MethodHandles.lookup(), "_", VarHandle.class, int[].class);
            VarHandle b = ConstantBootstraps.fieldVarHandle(MethodHandles.lookup(), "no", VarHandle.class, Object.class, int.class);
            VarHandle c = ConstantBootstraps.staticFieldVarHandle(MethodHandles.lookup(), "no", VarHandle.class, Object.class, int.class);
            //@ check a != null && b != null && c != null;
        } catch (IllegalArgumentException | NoSuchFieldError e) {
        }
    }

    public static void nullName(/*@ nullable */ String z) {
        //@ assume z == null;
        try {
            ConstantBootstraps.enumConstant(MethodHandles.lookup(), z, Thread.State.class);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }
}
