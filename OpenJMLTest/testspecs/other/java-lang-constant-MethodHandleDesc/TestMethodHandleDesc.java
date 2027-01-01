import java.lang.constant.*;
import java.util.*;
import java.lang.invoke.*;

public class TestMethodHandleDesc {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create(ConstantDescs.CD_String, ConstantDescs.MTD_void);
        type(ConstantDescs.BSM_INVOKE);
        resolve(ConstantDescs.BSM_INVOKE);
        asType(ConstantDescs.BSM_INVOKE);
        nullOwner(null);
        System.out.println("DONE");
    }

    public static void create(ClassDesc c, MethodTypeDesc m) {
        try {
            DirectMethodHandleDesc a = MethodHandleDesc.ofMethod(DirectMethodHandleDesc.Kind.STATIC, c, "m", m);
            DirectMethodHandleDesc b = MethodHandleDesc.of(DirectMethodHandleDesc.Kind.STATIC, c, "m", "()V");
            DirectMethodHandleDesc f = MethodHandleDesc.ofField(DirectMethodHandleDesc.Kind.GETTER, c, "f", c);
            DirectMethodHandleDesc k = MethodHandleDesc.ofConstructor(c, c);
            //@ check a.kind() == DirectMethodHandleDesc.Kind.STATIC && b.kind() == DirectMethodHandleDesc.Kind.STATIC && f.kind() == DirectMethodHandleDesc.Kind.GETTER && k.kind() == DirectMethodHandleDesc.Kind.CONSTRUCTOR;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void type(MethodHandleDesc h) {
        MethodTypeDesc m = h.invocationType();
        boolean e = h.equals(null);
        //@ check m != null && !e;
    }

    public static void resolve(MethodHandleDesc h) {
        try {
            MethodHandle m = h.resolveConstantDesc(MethodHandles.lookup());
            //@ check m != null;
        } catch (ReflectiveOperationException e) {
        }
    }

    public static void asType(MethodHandleDesc h) {
        MethodTypeDesc m = h.invocationType();
        MethodHandleDesc g = h.asType(m);
        //@ check g != null;
    }

    public static void nullOwner(/*@ nullable */ ClassDesc z) {
        //@ assume z == null;
        try {
            MethodHandleDesc.ofConstructor(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }
}
