import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestVolatileCallSite {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create(MethodHandles.constant(int.class, 3), MethodType.methodType(int.class));
        set(new VolatileCallSite(MethodHandles.constant(int.class, 3)), MethodHandles.constant(int.class, 3));
        badType(new VolatileCallSite(MethodHandles.constant(int.class, 3)), MethodHandles.identity(int.class));
        nullTarget(new VolatileCallSite(MethodHandles.constant(int.class, 3)), null);
        System.out.println("DONE");
    }

    public static void create(MethodHandle m, MethodType y) {
        VolatileCallSite c = new VolatileCallSite(m);
        VolatileCallSite d = new VolatileCallSite(y);
        MethodHandle h = c.getTarget();
        //@ check h == m && d.type() == y && c.type() == m.type();
    }

    public static void set(VolatileCallSite c, MethodHandle m) {
        //@ assume m.type() == c.type();
        c.setTarget(m);
        MethodHandle h = c.getTarget();
        MethodHandle d = c.dynamicInvoker();
        //@ check h == m && d.type() == c.type();
    }

    public static void badType(VolatileCallSite c, MethodHandle m) {
        //@ assume m.type() != c.type();
        try {
            c.setTarget(m);
            //@ unreachable;
        } catch (WrongMethodTypeException e) {
        }
    }

    public static void nullTarget(VolatileCallSite c, /*@ nullable */ MethodHandle z) {
        //@ assume z == null;
        try {
            c.setTarget(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
