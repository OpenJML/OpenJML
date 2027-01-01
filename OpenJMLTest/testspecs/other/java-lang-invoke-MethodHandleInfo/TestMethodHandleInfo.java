import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;
import java.lang.reflect.*;

public class TestMethodHandleInfo {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(sample());
        reflect(sample());
        badKind();
        badKindToString();
        nullName(null);
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc
    static MethodHandleInfo sample() {
        try {
            return MethodHandles.lookup().revealDirect(MethodHandles.lookup().findVirtual(String.class, "length", MethodType.methodType(int.class)));
        } catch (Throwable e) {
            throw new RuntimeException(e);
        }
    }

    public static void query(MethodHandleInfo i) {
        int k = i.getReferenceKind();
        Class<?> c = i.getDeclaringClass();
        String n = i.getName();
        MethodType m = i.getMethodType();
        int q = i.getModifiers();
        boolean v = i.isVarArgs();
        String s = MethodHandleInfo.referenceKindToString(k);
        String r = MethodHandleInfo.toString(k, c, n, m);
        //@ check 1 <= k <= 9 && s != null && r != null && MethodHandleInfo.REF_invokeInterface == 9;
    }

    public static void reflect(MethodHandleInfo i) {
        try {
            Method m = i.reflectAs(Method.class, MethodHandles.lookup());
            //@ check m != null;
        } catch (IllegalArgumentException | ClassCastException e) {
        }
    }

    public static void badKind() {
        try {
            MethodHandleInfo.referenceKindToString(0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badKindToString() {
        try {
            MethodHandleInfo.toString(10, String.class, "a", MethodType.methodType(int.class));
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullName(/*@ nullable */ String z) {
        //@ assume z == null;
        try {
            MethodHandleInfo.toString(1, String.class, z, MethodType.methodType(int.class));
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
