import java.lang.constant.*;
import java.util.*;
import java.lang.invoke.*;

public class TestDynamicCallSiteDesc {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create(ConstantDescs.BSM_INVOKE, ConstantDescs.MTD_void);
        defaults(ConstantDescs.BSM_INVOKE, ConstantDescs.MTD_void);
        rename(ConstantDescs.BSM_INVOKE, ConstantDescs.MTD_void);
        nullType(ConstantDescs.BSM_INVOKE, null);
        nullLookup(ConstantDescs.BSM_INVOKE, ConstantDescs.MTD_void, null);
        System.out.println("DONE");
    }

    public static void create(DirectMethodHandleDesc d, MethodTypeDesc m) {
        try {
            DynamicCallSiteDesc a = DynamicCallSiteDesc.of(d, "x", m, "p", "q");
            int n = a.bootstrapArgs().length;
            boolean b = a.invocationName().equals("x");
            MethodTypeDesc y = a.invocationType();
            MethodHandleDesc h = a.bootstrapMethod();
            //@ check n == 2 && b && y == m && h == d;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void defaults(DirectMethodHandleDesc d, MethodTypeDesc m) {
        DynamicCallSiteDesc a = DynamicCallSiteDesc.of(d, m);
        DynamicCallSiteDesc b = a.withArgs("x");
        int n = a.bootstrapArgs().length;
        int k = b.bootstrapArgs().length;
        MethodTypeDesc y = b.invocationType();
        boolean e = a.equals(a);
        int h = a.hashCode();
        String s = a.toString();
        //@ check n == 0 && k == 1 && y == m && e;
    }

    public static void rename(DirectMethodHandleDesc d, MethodTypeDesc m) {
        try {
            DynamicCallSiteDesc a = DynamicCallSiteDesc.of(d, "x", m);
            DynamicCallSiteDesc b = a.withNameAndType("y", m);
            boolean e = b.invocationName().equals("y");
            int k = b.bootstrapArgs().length;
            //@ check e && k == 0;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullType(DirectMethodHandleDesc d, /*@ nullable */ MethodTypeDesc z) {
        //@ assume z == null;
        try {
            DynamicCallSiteDesc.of(d, z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullLookup(DirectMethodHandleDesc d, MethodTypeDesc m, /*@ nullable */ MethodHandles.Lookup z) {
        //@ assume z == null;
        try {
            DynamicCallSiteDesc.of(d, m).resolveCallSiteDesc(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (Throwable e) {
        }
    }
}
