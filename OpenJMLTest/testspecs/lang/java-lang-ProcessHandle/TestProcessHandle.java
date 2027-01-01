import java.lang.*;
import java.util.*;

public class TestProcessHandle {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(ProcessHandle.current());
        info(ProcessHandle.current());
        end(ProcessHandle.current());
        nullCompare(ProcessHandle.current(), null);
        System.out.println("DONE");
    }

    public static void query(ProcessHandle h) {
        long a = h.pid();
        long b = h.pid();
        Object p = h.parent();
        Object c = h.children();
        Object d = h.descendants();
        Object i = ProcessHandle.allProcesses();
        Object q = ProcessHandle.of(a);
        boolean n = h.supportsNormalTermination();
        boolean l = h.isAlive();
        boolean e = h.equals(null);
        int x = h.hashCode();
        int y = h.compareTo(h);
        //@ check a == b && !e;
    }

    public static void info(ProcessHandle h) {
        ProcessHandle.Info i = h.info();
        Object a = i.command();
        Object b = i.commandLine();
        Object c = i.arguments();
        Object d = i.startInstant();
        Object e = i.totalCpuDuration();
        Object f = i.user();
        //@ check a != null && f != null;
    }

    public static void end(ProcessHandle h) {
        try {
            Object f = h.onExit();
            boolean a = h.destroy();
            boolean b = h.destroyForcibly();
            //@ check f != null;
        } catch (IllegalStateException e) {
        }
    }

    public static void nullCompare(ProcessHandle h, /*@ nullable */ ProcessHandle z) {
        //@ assume z == null;
        try {
            h.compareTo(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
