import java.lang.constant.*;
import java.util.*;
import java.lang.invoke.*;

public class TestConstantDescs {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        bootstraps(ConstantDescs.CD_String);
        constants();
        nullName(ConstantDescs.CD_String, null);
        System.out.println("DONE");
    }

    public static void bootstraps(ClassDesc c) {
        try {
            DirectMethodHandleDesc a = ConstantDescs.ofCallsiteBootstrap(c, "m", c);
            DirectMethodHandleDesc b = ConstantDescs.ofConstantBootstrap(c, "m", c, c);
            boolean x = a.methodName().equals("m");
            //@ check x && b != null;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void constants() {
        //@ check ConstantDescs.CD_int != null && ConstantDescs.NULL != null && ConstantDescs.BSM_INVOKE != null;
        //@ check ConstantDescs.DEFAULT_NAME == "_" && ConstantDescs.INIT_NAME == "<init>";
    }

    public static void nullName(ClassDesc c, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            ConstantDescs.ofCallsiteBootstrap(c, z, c);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }
}
