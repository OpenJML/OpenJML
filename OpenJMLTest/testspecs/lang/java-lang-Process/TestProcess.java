import java.lang.*;
import java.util.*;
import java.io.*;
import java.nio.charset.*;
import java.util.concurrent.*;

public class TestProcess {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        waitFor(sample());
        streams(sample());
        readers(sample());
        information(sample());
        destroy(sample());
        nullUnit(sample(), null);
        nullCharset(sample(), null);
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc
    static Process sample() {
        try {
            return new ProcessBuilder(List.of("true")).start();
        } catch (IOException e) {
            throw new RuntimeException(e);
        }
    }

    public static void waitFor(Process p) {
        try {
            p.waitFor();
            boolean a = p.isAlive();
            boolean b = p.waitFor(1, TimeUnit.SECONDS);
            //@ check !a && b;
        } catch (InterruptedException e) {
        }
    }

    public static void streams(Process p) {
        OutputStream o = p.getOutputStream();
        InputStream i = p.getInputStream();
        InputStream e = p.getErrorStream();
        boolean b = o != null && i != null && e != null;
        //@ check b;
    }

    public static void readers(Process p) {
        try {
            BufferedReader r = p.inputReader();
            BufferedReader s = p.errorReader(StandardCharsets.UTF_8);
            BufferedWriter w = p.outputWriter();
            //@ check r != null && s != null && w != null;
        } catch (IllegalStateException e) {
        }
    }

    public static void information(Process p) {
        try {
            long n = p.pid();
            Object a = p.toHandle();
            Object b = p.info();
            Object c = p.children();
            Object d = p.descendants();
            boolean s = p.supportsNormalTermination();
            Object f = p.onExit();
            //@ check a != null && f != null;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void destroy(Process p) {
        try {
            p.waitFor();
            p.destroy();
            Process q = p.destroyForcibly();
            boolean a = p.isAlive();
            int x = p.exitValue();
            //@ check !a;
        } catch (InterruptedException | IllegalThreadStateException e) {
        }
    }

    public static void nullUnit(Process p, /*@ nullable */ TimeUnit u) {
        //@ assume u == null;
        try {
            p.waitFor(1, u);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (InterruptedException e) {
        }
    }

    public static void nullCharset(Process p, /*@ nullable */ Charset u) {
        //@ assume u == null;
        try {
            p.inputReader(u);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
