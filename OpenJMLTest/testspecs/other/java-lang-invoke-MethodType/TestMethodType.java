import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestMethodType {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create();
        createMany();
        query(MethodType.methodType(int.class, String.class, long.class));
        parameter(MethodType.methodType(int.class, String.class, long.class));
        parameterOut(MethodType.methodType(int.class, String.class, long.class));
        parameterNegative(MethodType.methodType(int.class, String.class, long.class));
        change(MethodType.methodType(int.class, String.class, long.class));
        extend(MethodType.methodType(int.class, String.class, long.class));
        convert(MethodType.methodType(int.class, String.class, long.class));
        ofDescriptor();
        voidParameter();
        genericTooMany();
        dropOut(MethodType.methodType(int.class, String.class, long.class));
        nullReturn(null);
        nullChange(MethodType.methodType(int.class, String.class, long.class), null);
        System.out.println("DONE");
    }

    public static void create() {
        MethodType a = MethodType.methodType(int.class);
        MethodType b = MethodType.methodType(int.class, String.class);
        MethodType c = MethodType.methodType(void.class, b);
        MethodType g = MethodType.genericMethodType(3);
        MethodType h = MethodType.genericMethodType(3, true);
        //@ check a.parameterCount() == 0 && b.parameterCount() == 1 && c.parameterCount() == 1 && g.parameterCount() == 3 && h.parameterCount() == 4;
        //@ check a.returnType() == int.class && c.returnType() == void.class && b.parameterType(0) == String.class;
    }

    public static void createMany() {
        try {
            MethodType a = MethodType.methodType(int.class, String.class, long.class);
            MethodType b = MethodType.methodType(int.class, new Class<?>[]{String.class});
            MethodType c = MethodType.methodType(int.class, List.of(String.class));
            //@ check a.parameterCount() == 2 && b.parameterCount() == 1 && c.parameterCount() == 1;
        } catch (IllegalArgumentException | NullPointerException e) {
        }
    }

    public static void query(MethodType m) {
        int n = m.parameterCount();
        Class<?> r = m.returnType();
        int k = m.parameterArray().length;
        int l = m.parameterList().size();
        Class<?> z = m.lastParameterType();
        boolean p = m.hasPrimitives();
        boolean w = m.hasWrappers();
        String s = m.toMethodDescriptorString();
        String d = m.descriptorString();
        String x = m.toString();
        boolean e = m.equals(m);
        int h = m.hashCode();
        Object o = m.describeConstable();
        //@ check 0 <= n <= 255 && k == n && l == n && e && s != null && o != null;
    }

    public static void parameter(MethodType m) {
        //@ assume m.parameterCount() == 2;
        Class<?> a = m.parameterType(1);
        //@ check a != null;
    }

    public static void parameterOut(MethodType m) {
        try {
            m.parameterType(m.parameterCount());
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void parameterNegative(MethodType m) {
        try {
            m.parameterType(-1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void change(MethodType m) {
        //@ assume m.parameterCount() == 2;
        MethodType a = m.changeParameterType(1, int.class);
        MethodType b = m.changeReturnType(void.class);
        MethodType c = m.dropParameterTypes(0, 1);
        //@ check a.parameterType(1) == int.class && a.parameterCount() == 2 && b.returnType() == void.class && c.parameterCount() == 1 && c.returnType() == m.returnType();
    }

    public static void extend(MethodType m) {
        //@ assume m.parameterCount() == 2;
        try {
            MethodType a = m.insertParameterTypes(1, int.class, int.class);
            MethodType b = m.appendParameterTypes(int.class);
            MethodType c = m.insertParameterTypes(0, List.of(int.class));
            MethodType d = m.appendParameterTypes(List.of(int.class));
            //@ check a.parameterCount() == 4 && b.parameterCount() == 3 && c.parameterCount() == 3 && d.parameterCount() == 3;
        } catch (IllegalArgumentException | NullPointerException e) {
        }
    }

    public static void convert(MethodType m) {
        int n = m.parameterCount();
        MethodType a = m.erase();
        MethodType b = m.generic();
        MethodType c = m.wrap();
        MethodType d = m.unwrap();
        boolean p = c.hasPrimitives();
        boolean w = d.hasWrappers();
        //@ check a.parameterCount() == n && b.returnType() == Object.class && !p && !w;
    }

    public static void ofDescriptor() {
        try {
            MethodType a = MethodType.fromMethodDescriptorString("(I)V", null);
            //@ check a != null;
        } catch (IllegalArgumentException | TypeNotPresentException e) {
        }
    }

    public static void voidParameter() {
        try {
            MethodType.methodType(int.class, void.class);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void genericTooMany() {
        try {
            MethodType.genericMethodType(256);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void dropOut(MethodType m) {
        //@ assume m.parameterCount() == 2;
        try {
            m.dropParameterTypes(1, 3);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void nullReturn(/*@ nullable */ Class<?> z) {
        //@ assume z == null;
        try {
            MethodType.methodType(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullChange(MethodType m, /*@ nullable */ Class<?> z) {
        //@ assume z == null;
        try {
            m.changeReturnType(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
