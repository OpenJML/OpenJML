import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestVarHandle {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(MethodHandles.arrayElementVarHandle(int[].class));
        behavior(MethodHandles.arrayElementVarHandle(int[].class));
        fences(new int[]{1});
        modes();
        read(MethodHandles.arrayElementVarHandle(int[].class), new int[]{1, 2});
        write(MethodHandles.arrayElementVarHandle(int[].class), new int[]{1, 2});
        compare(MethodHandles.arrayElementVarHandle(int[].class), new int[]{1, 2});
        compareWeak(MethodHandles.arrayElementVarHandle(int[].class), new int[]{1, 2});
        exchange(MethodHandles.arrayElementVarHandle(int[].class), new int[]{1, 2});
        getSet(MethodHandles.arrayElementVarHandle(int[].class), new int[]{1, 2});
        getAdd(MethodHandles.arrayElementVarHandle(int[].class), new int[]{1, 2});
        getBitwiseOr(MethodHandles.arrayElementVarHandle(int[].class), new int[]{1, 2});
        getBitwiseAnd(MethodHandles.arrayElementVarHandle(int[].class), new int[]{1, 2});
        getBitwiseXor(MethodHandles.arrayElementVarHandle(int[].class), new int[]{1, 2});
        descriptors(ConstantDescs.CD_String);
        arrayDescriptor(ConstantDescs.CD_int.arrayType());
        resolve(VarHandle.VarHandleDesc.ofArray(ConstantDescs.CD_int.arrayType()));
        nullMode(MethodHandles.arrayElementVarHandle(int[].class), null);
        notArray(ConstantDescs.CD_int);
        System.out.println("DONE");
    }

    public static void query(VarHandle v) {
        Class<?> a = v.varType();
        Class<?> b = v.varType();
        Object c = v.coordinateTypes();
        MethodType m = v.accessModeType(VarHandle.AccessMode.GET);
        boolean s = v.isAccessModeSupported(VarHandle.AccessMode.GET);
        MethodHandle h = v.toMethodHandle(VarHandle.AccessMode.GET);
        Object o = v.describeConstable();
        String t = v.toString();
        //@ check a == b && m != null && h != null && o != null && t != null;
    }

    public static void behavior(VarHandle v) {
        VarHandle a = v.withInvokeExactBehavior();
        VarHandle b = v.withInvokeBehavior();
        boolean x = a.hasInvokeExactBehavior();
        boolean y = b.hasInvokeExactBehavior();
        //@ check x && !y && a.varType() == v.varType();
    }

    public static void fences(int[] a) {
        int k = a.length;
        VarHandle.fullFence();
        VarHandle.acquireFence();
        VarHandle.releaseFence();
        VarHandle.loadLoadFence();
        VarHandle.storeStoreFence();
        int n = a.length;
        //@ check n == k;
    }

    public static void modes() {
        try {
            VarHandle.AccessMode a = VarHandle.AccessMode.valueFromMethodName("get");
            String s = a.methodName();
            boolean b = s.equals("get");
            //@ check b;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void read(VarHandle v, int[] a) {
        try {
            /*@ nullable */ Object x0 = v.get(a, 0);
            /*@ nullable */ Object x1 = v.getVolatile(a, 0);
            /*@ nullable */ Object x2 = v.getOpaque(a, 0);
            /*@ nullable */ Object x3 = v.getAcquire(a, 0);
            boolean b = v != null;
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void write(VarHandle v, int[] a) {
        try {
            v.set(a, 0, 5);
            v.setVolatile(a, 0, 5);
            v.setOpaque(a, 0, 5);
            v.setRelease(a, 0, 5);
            boolean b = v != null;
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void compare(VarHandle v, int[] a) {
        try {
            boolean x0 = v.compareAndSet(a, 0, 1, 2);
            boolean x1 = v.weakCompareAndSet(a, 0, 1, 2);
            boolean b = v != null;
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void compareWeak(VarHandle v, int[] a) {
        try {
            boolean x0 = v.weakCompareAndSetPlain(a, 0, 1, 2);
            boolean x1 = v.weakCompareAndSetAcquire(a, 0, 1, 2);
            boolean x2 = v.weakCompareAndSetRelease(a, 0, 1, 2);
            boolean b = v != null;
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void exchange(VarHandle v, int[] a) {
        try {
            /*@ nullable */ Object x0 = v.compareAndExchange(a, 0, 1, 2);
            /*@ nullable */ Object x1 = v.compareAndExchangeAcquire(a, 0, 1, 2);
            /*@ nullable */ Object x2 = v.compareAndExchangeRelease(a, 0, 1, 2);
            boolean b = v != null;
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void getSet(VarHandle v, int[] a) {
        try {
            /*@ nullable */ Object x0 = v.getAndSet(a, 0, 1);
            /*@ nullable */ Object x1 = v.getAndSetAcquire(a, 0, 1);
            /*@ nullable */ Object x2 = v.getAndSetRelease(a, 0, 1);
            boolean b = v != null;
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void getAdd(VarHandle v, int[] a) {
        try {
            /*@ nullable */ Object x0 = v.getAndAdd(a, 0, 1);
            /*@ nullable */ Object x1 = v.getAndAddAcquire(a, 0, 1);
            /*@ nullable */ Object x2 = v.getAndAddRelease(a, 0, 1);
            boolean b = v != null;
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void getBitwiseOr(VarHandle v, int[] a) {
        try {
            /*@ nullable */ Object x0 = v.getAndBitwiseOr(a, 0, 1);
            /*@ nullable */ Object x1 = v.getAndBitwiseOrAcquire(a, 0, 1);
            /*@ nullable */ Object x2 = v.getAndBitwiseOrRelease(a, 0, 1);
            boolean b = v != null;
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void getBitwiseAnd(VarHandle v, int[] a) {
        try {
            /*@ nullable */ Object x0 = v.getAndBitwiseAnd(a, 0, 1);
            /*@ nullable */ Object x1 = v.getAndBitwiseAndAcquire(a, 0, 1);
            /*@ nullable */ Object x2 = v.getAndBitwiseAndRelease(a, 0, 1);
            boolean b = v != null;
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void getBitwiseXor(VarHandle v, int[] a) {
        try {
            /*@ nullable */ Object x0 = v.getAndBitwiseXor(a, 0, 1);
            /*@ nullable */ Object x1 = v.getAndBitwiseXorAcquire(a, 0, 1);
            /*@ nullable */ Object x2 = v.getAndBitwiseXorRelease(a, 0, 1);
            boolean b = v != null;
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void descriptors(ClassDesc c) {
        try {
            VarHandle.VarHandleDesc a = VarHandle.VarHandleDesc.ofField(c, "x", c);
            VarHandle.VarHandleDesc b = VarHandle.VarHandleDesc.ofStaticField(c, "x", c);
            String s = a.toString();
            //@ check a.varType() == c && b.varType() == c;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void arrayDescriptor(ClassDesc c) {
        //@ assume c.isArray();
        VarHandle.VarHandleDesc a = VarHandle.VarHandleDesc.ofArray(c);
        //@ check a != null;
    }

    public static void resolve(VarHandle.VarHandleDesc d) {
        try {
            VarHandle h = d.resolveConstantDesc(MethodHandles.lookup());
            //@ check h != null;
        } catch (ReflectiveOperationException e) {
        }
    }

    public static void nullMode(VarHandle v, /*@ nullable */ VarHandle.AccessMode z) {
        //@ assume z == null;
        try {
            v.accessModeType(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void notArray(ClassDesc c) {
        //@ assume !c.isArray();
        try {
            VarHandle.VarHandleDesc.ofArray(c);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }
}
