import java.lang.*;
import java.util.*;
import java.util.concurrent.ThreadFactory;

public class TestThreadBuilder {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        platform(Thread.ofPlatform(), () -> { });
        virtual(Thread.ofVirtual(), () -> { });
        general(Thread.ofVirtual(), (t, e) -> { });
        badPriority(Thread.ofPlatform());
        badStack(Thread.ofPlatform());
        badStart(Thread.ofPlatform());
        nullTask(Thread.ofPlatform(), null);
        nullGroup(Thread.ofPlatform(), null);
        nullName(Thread.ofPlatform(), null);
        handler((x, e) -> { }, new Thread());
        System.out.println("DONE");
    }

    public static void platform(Thread.Builder.OfPlatform b, Runnable r) {
        Thread.Builder.OfPlatform c = b.name("x").name("y", 1).daemon(true).daemon().priority(3).stackSize(0);
        Thread.Builder.OfPlatform d = b.inheritInheritableThreadLocals(false);
        Thread t = c.unstarted(r);
        ThreadFactory f = c.factory();
        //@ check c == b && d == b && t != null;
    }

    public static void virtual(Thread.Builder.OfVirtual b, Runnable r) {
        try {
            Thread.Builder.OfVirtual c = b.name("x").inheritInheritableThreadLocals(true);
            Thread t = c.start(r);
            //@ check c == b && t != null;
        } catch (RuntimeException e) {
        }
    }

    public static void general(Thread.Builder b, Thread.UncaughtExceptionHandler h) {
        Thread.Builder c = b.uncaughtExceptionHandler(h);
        Thread.Builder d = b.name("a", 0);
        //@ check c == b && d == b;
    }

    public static void badPriority(Thread.Builder.OfPlatform b) {
        try {
            b.priority(0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badStack(Thread.Builder.OfPlatform b) {
        try {
            b.stackSize(-1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badStart(Thread.Builder.OfPlatform b) {
        try {
            b.name("x", -1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullTask(Thread.Builder.OfPlatform b, /*@ nullable */ Runnable r) {
        //@ assume r == null;
        try {
            b.unstarted(r);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullGroup(Thread.Builder.OfPlatform b, /*@ nullable */ ThreadGroup g) {
        //@ assume g == null;
        try {
            b.group(g);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullName(Thread.Builder.OfPlatform b, /*@ nullable */ String g) {
        //@ assume g == null;
        try {
            b.name(g);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void handler(Thread.UncaughtExceptionHandler h, Thread t) {
        try {
            h.uncaughtException(t, new RuntimeException());
            boolean b = h != null;
            //@ check b;
        } catch (RuntimeException e) {
        }
    }
}
