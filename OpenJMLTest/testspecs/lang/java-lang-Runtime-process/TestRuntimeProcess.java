import java.lang.*;
import java.util.*;
import java.io.*;

public class TestRuntimeProcess {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        memory(Runtime.getRuntime());
        hooks(Runtime.getRuntime(), new Thread(() -> { }));
        exec(Runtime.getRuntime());
        execEmpty(Runtime.getRuntime());
        execNone(Runtime.getRuntime());
        execNull(Runtime.getRuntime(), null);
        hookNull(Runtime.getRuntime(), null);
        loadNull(Runtime.getRuntime(), null);
        System.out.println("DONE");
    }

    public static void memory(Runtime r) {
        int n = r.availableProcessors();
        long f = r.freeMemory();
        long t = r.totalMemory();
        long m = r.maxMemory();
        r.gc();
        //@ check n >= 1 && f >= 0 && t >= 0 && m >= 0;
    }

    public static void hooks(Runtime r, Thread t) {
        try {
            r.addShutdownHook(t);
            boolean b = r.removeShutdownHook(t);
            boolean c = b || !b;
            //@ check c;
        } catch (IllegalArgumentException | IllegalStateException e) {
        }
    }

    public static void exec(Runtime r) {
        try {
            Process p = r.exec("true");
            Process q = r.exec(new String[]{"true"});
            Process s = r.exec("true", null);
            Process u = r.exec("true", null, null);
            Process v = r.exec(new String[]{"true"}, null);
            Process w = r.exec(new String[]{"true"}, null, null);
            //@ check p != q;
        } catch (IOException | NullPointerException e) {
        }
    }

    public static void execEmpty(Runtime r) {
        try {
            r.exec("");
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        } catch (IOException e) {
        }
    }

    public static void execNone(Runtime r) {
        try {
            r.exec(new String[0]);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        } catch (IOException e) {
        }
    }

    public static void execNull(Runtime r, /*@ nullable */ String s) {
        //@ assume s == null;
        try {
            r.exec(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException e) {
        }
    }

    public static void hookNull(Runtime r, /*@ nullable */ Thread s) {
        //@ assume s == null;
        try {
            r.addShutdownHook(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void loadNull(Runtime r, /*@ nullable */ String s) {
        //@ assume s == null;
        try {
            r.load(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
