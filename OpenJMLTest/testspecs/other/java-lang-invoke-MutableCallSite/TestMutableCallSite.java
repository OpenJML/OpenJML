import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestMutableCallSite {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create(MethodHandles.constant(int.class, 3), MethodType.methodType(int.class));
        set(new MutableCallSite(MethodHandles.constant(int.class, 3)), MethodHandles.constant(int.class, 3));
        badType(new MutableCallSite(MethodHandles.constant(int.class, 3)), MethodHandles.identity(int.class));
        nullTarget(new MutableCallSite(MethodHandles.constant(int.class, 3)), null);
        sync(new MutableCallSite(MethodHandles.constant(int.class, 3)));
        syncNull(null);
        System.out.println("DONE");
    }

    public static void create(MethodHandle m, MethodType y) {
        MutableCallSite c = new MutableCallSite(m);
        MutableCallSite d = new MutableCallSite(y);
        MethodHandle h = c.getTarget();
        //@ check h == m && d.type() == y && c.type() == m.type();
    }

    public static void set(MutableCallSite c, MethodHandle m) {
        //@ assume m.type() == c.type();
        c.setTarget(m);
        MethodHandle h = c.getTarget();
        MethodHandle d = c.dynamicInvoker();
        //@ check h == m && d.type() == c.type();
    }

    public static void badType(MutableCallSite c, MethodHandle m) {
        //@ assume m.type() != c.type();
        try {
            c.setTarget(m);
            //@ unreachable;
        } catch (WrongMethodTypeException e) {
        }
    }

    public static void nullTarget(MutableCallSite c, /*@ nullable */ MethodHandle z) {
        //@ assume z == null;
        try {
            c.setTarget(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void sync(MutableCallSite c) {
        MethodType a = c.type();
        MutableCallSite.syncAll(new MutableCallSite[]{c});
        MethodType b = c.type();
        //@ check a == b;
    }

    public static void syncNull(MutableCallSite /*@ nullable */ [] z) {
        //@ assume z == null;
        try {
            MutableCallSite.syncAll(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
