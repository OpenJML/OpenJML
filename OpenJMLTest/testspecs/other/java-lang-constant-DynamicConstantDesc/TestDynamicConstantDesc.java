import java.lang.constant.*;
import java.util.*;
import java.lang.invoke.*;

public class TestDynamicConstantDesc {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create(ConstantDescs.BSM_INVOKE, ConstantDescs.CD_String);
        defaults(ConstantDescs.BSM_INVOKE, ConstantDescs.CD_String);
        canonical(ConstantDescs.BSM_INVOKE, ConstantDescs.CD_String);
        resolve(ConstantDescs.TRUE);
        nullName(ConstantDescs.BSM_INVOKE, ConstantDescs.CD_String, null);
        System.out.println("DONE");
    }

    public static void create(DirectMethodHandleDesc d, ClassDesc c) {
        try {
            DynamicConstantDesc<String> a = DynamicConstantDesc.ofNamed(d, "x", c, "p");
            int n = a.bootstrapArgs().length;
            int k = a.bootstrapArgsList().size();
            boolean b = a.constantName().equals("x");
            ClassDesc y = a.constantType();
            DirectMethodHandleDesc h = a.bootstrapMethod();
            //@ check n == 1 && k == 1 && b && y == c && h == d;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void defaults(DirectMethodHandleDesc d, ClassDesc c) {
        DynamicConstantDesc<String> a = DynamicConstantDesc.of(d);
        DynamicConstantDesc<String> b = DynamicConstantDesc.of(d, "p", "q");
        int n = a.bootstrapArgs().length;
        int k = b.bootstrapArgs().length;
        boolean e = a.equals(a);
        int h = a.hashCode();
        String s = a.toString();
        //@ check n == 0 && k == 2 && e;
    }

    public static void canonical(DirectMethodHandleDesc d, ClassDesc c) {
        try {
            ConstantDesc a = DynamicConstantDesc.ofCanonical(d, "x", c, new ConstantDesc[]{"p"});
            //@ check a != null;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void resolve(DynamicConstantDesc<Boolean> x) {
        try {
            /*@ nullable */ Boolean b = x.resolveConstantDesc(MethodHandles.lookup());
            boolean c = b == null || b != null;
            //@ check c;
        } catch (ReflectiveOperationException e) {
        }
    }

    public static void nullName(DirectMethodHandleDesc d, ClassDesc c, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            DynamicConstantDesc.ofNamed(d, z, c);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }
}
