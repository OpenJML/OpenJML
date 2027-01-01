import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestConstantCallSite {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create(MethodHandles.constant(int.class, 3));
        set(new ConstantCallSite(MethodHandles.constant(int.class, 3)), MethodHandles.constant(int.class, 3));
        nullTarget(null);
        System.out.println("DONE");
    }

    public static void create(MethodHandle m) {
        ConstantCallSite c = new ConstantCallSite(m);
        MethodHandle h = c.getTarget();
        MethodType y = c.type();
        MethodHandle d = c.dynamicInvoker();
        //@ check h == m && y == m.type() && d.type() == y;
    }

    public static void set(ConstantCallSite c, MethodHandle m) {
        try {
            c.setTarget(m);
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void nullTarget(/*@ nullable */ MethodHandle z) {
        //@ assume z == null;
        try {
            new ConstantCallSite(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
