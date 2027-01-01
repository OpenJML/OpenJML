import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestCallSite {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(new MutableCallSite(MethodHandles.constant(int.class, 3)));
        set(new MutableCallSite(MethodHandles.constant(int.class, 3)), MethodHandles.constant(int.class, 3));
        nullTarget(new MutableCallSite(MethodHandles.constant(int.class, 3)), null);
        System.out.println("DONE");
    }

    public static void query(CallSite c) {
        MethodType a = c.type();
        MethodHandle h = c.getTarget();
        MethodHandle d = c.dynamicInvoker();
        //@ check h.type() == a && d.type() == a;
    }

    public static void set(CallSite c, MethodHandle m) {
        //@ assume m.type() == c.type();
        try {
            c.setTarget(m);
            MethodHandle h = c.getTarget();
            //-RAC@ check h == m;
        } catch (UnsupportedOperationException | WrongMethodTypeException e) {
        }
    }

    public static void nullTarget(CallSite c, /*@ nullable */ MethodHandle z) {
        //@ assume z == null;
        try {
            c.setTarget(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (UnsupportedOperationException | WrongMethodTypeException e) {
        }
    }
}
