import java.lang.constant.*;
import java.util.*;
import java.lang.invoke.*;

public class TestDirectMethodHandleDesc {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        parts(ConstantDescs.BSM_INVOKE);
        kinds();
        System.out.println("DONE");
    }

    public static void parts(DirectMethodHandleDesc d) {
        int k = d.refKind();
        boolean i = d.isOwnerInterface();
        DirectMethodHandleDesc.Kind q = d.kind();
        ClassDesc o = d.owner();
        String n = d.methodName();
        String l = d.lookupDescriptor();
        //@ check k == q.refKind && i == q.isInterface && o != null && n != null && l != null;
    }

    public static void kinds() {
        try {
            DirectMethodHandleDesc.Kind a = DirectMethodHandleDesc.Kind.valueOf(5);
            DirectMethodHandleDesc.Kind b = DirectMethodHandleDesc.Kind.valueOf(6, true);
            //@ check a.refKind == 5 && b.refKind == 6;
        } catch (IllegalArgumentException e) {
        }
    }
}
