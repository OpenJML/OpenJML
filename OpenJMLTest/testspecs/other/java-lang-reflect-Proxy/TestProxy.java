import java.lang.reflect.*;
import java.util.*;

public class TestProxy {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create(new Zero());
        proxyClass();
        nullHandler(null);
        nullClass(null);
        nullProxy(null);
        notProxy("a");
        System.out.println("DONE");
    }

    static class Zero implements InvocationHandler {
        //@ public normal_behavior
        //@   ensures true;
        //@ pure
        public Zero() { }
        public /*@ nullable */ Object invoke(Object proxy, Method method, Object /*@ nullable */ [] args) { return 0; }
    }

    public static void create(InvocationHandler h) {
        try {
            Object p = Proxy.newProxyInstance(null, new Class<?>[]{Comparable.class}, h);
            InvocationHandler g = Proxy.getInvocationHandler(p);
            boolean b = Proxy.isProxyClass(p.getClass());
            //@ check g == h && b;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void proxyClass() {
        try {
            Class<?> c = Proxy.getProxyClass(null, Comparable.class);
            boolean b = Proxy.isProxyClass(c);
            //@ check b;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullHandler(/*@ nullable */ InvocationHandler z) {
        //@ assume z == null;
        try {
            Proxy.newProxyInstance(null, new Class<?>[]{Comparable.class}, z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullClass(/*@ nullable */ Class<?> z) {
        //@ assume z == null;
        try {
            Proxy.isProxyClass(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullProxy(/*@ nullable */ Object z) {
        //@ assume z == null;
        try {
            Proxy.getInvocationHandler(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void notProxy(Object p) {
        //@ assume !Proxy.isProxyClass(p.getClass());
        try {
            Proxy.getInvocationHandler(p);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }
}
