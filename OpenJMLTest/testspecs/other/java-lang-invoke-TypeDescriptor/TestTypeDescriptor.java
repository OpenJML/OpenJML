import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestTypeDescriptor {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        descriptor(String.class);
        field(String.class);
        array(String.class);
        method(MethodType.methodType(int.class, String.class, long.class));
        methodChange(MethodType.methodType(int.class, String.class, long.class));
        parameterOut(MethodType.methodType(int.class, String.class, long.class));
        System.out.println("DONE");
    }

    public static void descriptor(TypeDescriptor d) {
        String s = d.descriptorString();
        //@ check s != null;
    }

    public static void field(TypeDescriptor.OfField<Class<?>> d) {
        boolean a = d.isArray();
        boolean p = d.isPrimitive();
        /*@ nullable */ Class<?> c = d.componentType();
        //@ check c != null ==> a;
    }

    public static void array(TypeDescriptor.OfField<Class<?>> d) {
        try {
            Class<?> c = d.arrayType();
            //@ check c != null;
        } catch (IllegalStateException | UnsupportedOperationException e) {
        }
    }

    public static void method(TypeDescriptor.OfMethod<Class<?>, MethodType> d) {
        int n = d.parameterCount();
        Class<?> r = d.returnType();
        int k = d.parameterArray().length;
        int l = d.parameterList().size();
        MethodType c = d.changeReturnType(int.class);
        //@ check n >= 0 && k == n && l == n && c != null;
    }

    public static void methodChange(TypeDescriptor.OfMethod<Class<?>, MethodType> d) {
        //@ assume d.parameterCount() == 2;
        try {
            Class<?> p = d.parameterType(0);
            MethodType a = d.changeParameterType(1, int.class);
            MethodType b = d.dropParameterTypes(0, 1);
            MethodType c = d.insertParameterTypes(0, int.class);
            //@ check a != null && b != null && c != null;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void parameterOut(TypeDescriptor.OfMethod<Class<?>, MethodType> d) {
        try {
            d.parameterType(-1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }
}
