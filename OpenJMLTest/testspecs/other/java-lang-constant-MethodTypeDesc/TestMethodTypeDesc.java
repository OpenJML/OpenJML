import java.lang.constant.*;
import java.util.*;
import java.lang.invoke.*;

public class TestMethodTypeDesc {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty(ConstantDescs.CD_String);
        create(ConstantDescs.CD_String);
        parameter(MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_int, ConstantDescs.CD_long), ConstantDescs.CD_String);
        parameterOut(MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_int, ConstantDescs.CD_long), ConstantDescs.CD_String);
        parameterNegative(MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_int, ConstantDescs.CD_long), ConstantDescs.CD_String);
        changeReturn(MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_int, ConstantDescs.CD_long), ConstantDescs.CD_String);
        changeParameter(MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_int, ConstantDescs.CD_long), ConstantDescs.CD_String);
        drop(MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_int, ConstantDescs.CD_long), ConstantDescs.CD_String);
        insert(MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_int, ConstantDescs.CD_long), ConstantDescs.CD_String);
        dropOut(MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_int, ConstantDescs.CD_long), ConstantDescs.CD_String);
        insertOut(MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_int, ConstantDescs.CD_long), ConstantDescs.CD_String);
        resolve(MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_int, ConstantDescs.CD_long), ConstantDescs.CD_String);
        nullReturn(null);
        System.out.println("DONE");
    }

    public static void empty(ClassDesc c) {
        MethodTypeDesc m = MethodTypeDesc.of(c);
        int n = m.parameterCount();
        ClassDesc r = m.returnType();
        int k = m.parameterArray().length;
        int l = m.parameterList().size();
        //@ check n == 0 && r == c && k == 0 && l == 0;
    }

    public static void create(ClassDesc c) {
        try {
            MethodTypeDesc m = MethodTypeDesc.of(c, c, c);
            MethodTypeDesc p = MethodTypeDesc.of(c, List.of(c));
            MethodTypeDesc q = MethodTypeDesc.ofDescriptor("(I)V");
            int n = m.parameterCount();
            int k = p.parameterCount();
            //@ check n == 2 && k == 1 && q != null;
        } catch (IllegalArgumentException | NullPointerException e) {
        }
    }

    public static void parameter(MethodTypeDesc m, ClassDesc c) {
        //@ assume m.parameterCount() == 2;
        ClassDesc a = m.parameterType(1);
        String s = m.displayDescriptor();
        String d = m.descriptorString();
        boolean e = m.equals(null);
        //@ check a != null && s != null && d != null && !e;
    }

    public static void parameterOut(MethodTypeDesc m, ClassDesc c) {
        try {
            m.parameterType(m.parameterCount());
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void parameterNegative(MethodTypeDesc m, ClassDesc c) {
        try {
            m.parameterType(-1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void changeReturn(MethodTypeDesc m, ClassDesc c) {
        int n = m.parameterCount();
        MethodTypeDesc p = m.changeReturnType(c);
        int k = p.parameterCount();
        ClassDesc r = p.returnType();
        //@ check k == n && r == c;
    }

    public static void changeParameter(MethodTypeDesc m, ClassDesc c) {
        //@ assume m.parameterCount() == 2;
        try {
            MethodTypeDesc p = m.changeParameterType(1, c);
            int k = p.parameterCount();
            ClassDesc r = p.parameterType(1);
            //@ check k == 2 && r == c;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void drop(MethodTypeDesc m, ClassDesc c) {
        //@ assume m.parameterCount() == 2;
        MethodTypeDesc p = m.dropParameterTypes(0, 1);
        int k = p.parameterCount();
        //@ check k == 1;
    }

    public static void insert(MethodTypeDesc m, ClassDesc c) {
        //@ assume m.parameterCount() == 2;
        try {
            MethodTypeDesc p = m.insertParameterTypes(2, c, c);
            int k = p.parameterCount();
            //@ check k == 4;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void dropOut(MethodTypeDesc m, ClassDesc c) {
        //@ assume m.parameterCount() == 2;
        try {
            m.dropParameterTypes(1, 3);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void insertOut(MethodTypeDesc m, ClassDesc c) {
        //@ assume m.parameterCount() == 2;
        try {
            m.insertParameterTypes(3, c);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        } catch (IllegalArgumentException e) {
        }
    }

    public static void resolve(MethodTypeDesc m, ClassDesc c) {
        try {
            MethodType t = m.resolveConstantDesc(MethodHandles.lookup());
            //@ check t != null;
        } catch (ReflectiveOperationException e) {
        }
    }

    public static void nullReturn(/*@ nullable */ ClassDesc z) {
        //@ assume z == null;
        try {
            MethodTypeDesc.of(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
