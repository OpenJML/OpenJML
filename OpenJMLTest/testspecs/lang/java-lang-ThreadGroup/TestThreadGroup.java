import java.lang.*;
import java.util.*;

public class TestThreadGroup {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create();
        query(new ThreadGroup("g"));
        lists(new ThreadGroup("g"));
        settings(new ThreadGroup("g"));
        stop(new ThreadGroup("g"));
        suspend(new ThreadGroup("g"));
        resume(new ThreadGroup("g"));
        nullParent(null);
        nullList(new ThreadGroup("g"), null);
        System.out.println("DONE");
    }

    public static void create() {
        ThreadGroup g = new ThreadGroup("g");
        ThreadGroup h = new ThreadGroup(g, "h");
        /*@ nullable */ String s = g.getName();
        /*@ nullable */ ThreadGroup p = h.getParent();
        //@ check s == "g" && p == g;
    }

    public static void query(ThreadGroup g) {
        int n = g.activeCount();
        int m = g.activeGroupCount();
        int p = g.getMaxPriority();
        boolean a = g.parentOf(g);
        boolean b = g.isDestroyed();
        boolean d = g.isDaemon();
        g.checkAccess();
        //@ check n >= 0 && m >= 0 && 1 <= p <= 10 && a && !b;
    }

    public static void lists(ThreadGroup g) {
        /*@ nullable */ Thread[] a = new Thread[3];
        /*@ nullable */ ThreadGroup[] b = new ThreadGroup[3];
        int i = g.enumerate(a);
        int j = g.enumerate(a, false);
        int k = g.enumerate(b);
        int l = g.enumerate(b, true);
        //@ check i <= 3 && j <= 3 && k <= 3 && l <= 3;
    }

    public static void settings(ThreadGroup g) {
        g.setDaemon(true);
        g.setMaxPriority(4);
        g.interrupt();
        g.destroy();
        /*@ nullable */ String s = g.getName();
        /*@ nullable */ String r = g.getName();
        //@ check s == r;
    }

    public static void stop(ThreadGroup g) {
        try {
            g.stop();
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void suspend(ThreadGroup g) {
        try {
            g.suspend();
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void resume(ThreadGroup g) {
        try {
            g.resume();
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void nullParent(/*@ nullable */ ThreadGroup g) {
        //@ assume g == null;
        try {
            new ThreadGroup(g, "x");
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullList(ThreadGroup g, Thread /*@ nullable */ [] a) {
        //@ assume a == null;
        try {
            g.enumerate(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
