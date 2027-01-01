import java.lang.*;
import java.util.*;
import java.util.concurrent.ThreadFactory;

public class TestThreadSettings {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        settings(new Thread(() -> { }));
        badPriority(new Thread(() -> { }));
        nullName(new Thread(() -> { }), null);
        handlers(new Thread(() -> { }));
        statics(new Object());
        nullLock(null);
        enumerateNull(null);
        join(new Thread(() -> { }));
        badJoin(new Thread(() -> { }));
        badNanos(new Thread(() -> { }));
        create(new ThreadGroup("g"), () -> { });
        System.out.println("DONE");
    }

    public static void settings(Thread t) {
        t.setName("x");
        t.setPriority(5);
        String n = t.getName();
        int p = t.getPriority();
        /*@ nullable */ ThreadGroup g = t.getThreadGroup();
        Thread.State s = t.getState();
        StackTraceElement[] a = t.getStackTrace();
        t.checkAccess();
        //@ check n != null && 1 <= p <= 10 && s != null && a != null;
    }

    public static void badPriority(Thread t) {
        try {
            t.setPriority(11);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullName(Thread t, /*@ nullable */ String s) {
        //@ assume s == null;
        try {
            t.setName(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void handlers(Thread t) {
        /*@ nullable */ Thread.UncaughtExceptionHandler h = t.getUncaughtExceptionHandler();
        t.setUncaughtExceptionHandler(h);
        /*@ nullable */ Thread.UncaughtExceptionHandler d = Thread.getDefaultUncaughtExceptionHandler();
        Thread.setDefaultUncaughtExceptionHandler(d);
        /*@ nullable */ ClassLoader c = t.getContextClassLoader();
        t.setContextClassLoader(c);
        int p = t.getPriority();
        //@ check p <= 10;
    }

    public static void statics(Object o) {
        int n = Thread.activeCount();
        /*@ nullable */ Thread[] a = new Thread[2];
        int k = Thread.enumerate(a);
        boolean h = Thread.holdsLock(o);
        Object m = Thread.getAllStackTraces();
        //@ check n >= 0 && 0 <= k <= 2 && m != null;
    }

    public static void nullLock(/*@ nullable */ Object o) {
        //@ assume o == null;
        try {
            Thread.holdsLock(o);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void enumerateNull(Thread /*@ nullable */ [] a) {
        //@ assume a == null;
        try {
            Thread.enumerate(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void join(Thread t) {
        try {
            t.join(5);
            t.join(5, 5);
            String n = t.getName();
            //@ check n != null;
        } catch (InterruptedException e) {
        }
    }

    public static void badJoin(Thread t) {
        try {
            t.join(-1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        } catch (InterruptedException e) {
        }
    }

    public static void badNanos(Thread t) {
        try {
            t.join(1, 1000000);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        } catch (InterruptedException e) {
        }
    }

    public static void create(ThreadGroup g, Runnable r) {
        Thread a = new Thread();
        Thread b = new Thread(r);
        Thread c = new Thread(g, r);
        //@ check a != b && b != c;
    }
}
