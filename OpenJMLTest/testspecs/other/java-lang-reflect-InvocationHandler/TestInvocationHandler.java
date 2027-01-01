import java.lang.reflect.*;
import java.util.*;

public class TestInvocationHandler {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        invoke(new Zero(), sample());
        nullProxy(sample(), null);
        System.out.println("DONE");
    }

    static class Zero implements InvocationHandler {
        //@ public normal_behavior
        //@   ensures true;
        //@ pure
        public Zero() { }
        public /*@ nullable */ Object invoke(Object proxy, Method method, Object /*@ nullable */ [] args) { return 0; }
    }
    @org.jmlspecs.annotation.SkipEsc
    static Method sample() {
        try {
            return Comparable.class.getMethod("compareTo", Object.class);
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }

    public static void invoke(InvocationHandler h, Method m) {
        try {
            /*@ nullable */ Object r = h.invoke("a", m, null);
            boolean b = r == null || r != null;
            //@ check b;
        } catch (Throwable e) {
        }
    }

    public static void nullProxy(Method m, /*@ nullable */ Object z) {
        //@ assume z == null;
        try {
            InvocationHandler.invokeDefault(z, m);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (Throwable e) {
        }
    }
}
