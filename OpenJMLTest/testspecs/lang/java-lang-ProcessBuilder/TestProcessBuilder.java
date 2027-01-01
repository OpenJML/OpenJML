import java.lang.*;
import java.util.*;
import java.io.*;

public class TestProcessBuilder {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create(List.of("true"));
        settings(new ProcessBuilder("true"), new File("/"));
        redirect(new ProcessBuilder("true"), new File("/tmp/x"));
        redirects(new ProcessBuilder("true"), new File("/tmp/x"));
        badInput(new ProcessBuilder("true"), new File("/tmp/x"));
        badOutput(new ProcessBuilder("true"), new File("/tmp/x"));
        nullCommand(null);
        start(new ProcessBuilder("true"));
        startNone();
        wrong_directory(new ProcessBuilder("true"), new File("/"));
        wrong_redirect(new File("/tmp/x"));
        System.out.println("DONE");
    }

    public static void create(List<String> l) {
        ProcessBuilder b = new ProcessBuilder(l);
        List<String> c = b.command();
        /*@ nullable */ File d = b.directory();
        boolean m = b.redirectErrorStream();
        int n = new ProcessBuilder("a", "b").command().size();
        //@ check c == l && d == null && !m && n == 2;
    }

    public static void settings(ProcessBuilder b, File f) {
        ProcessBuilder c = b.directory(f).redirectErrorStream(true);
        /*@ nullable */ File d = b.directory();
        boolean m = b.redirectErrorStream();
        c.command("x", "y");
        /*@ nullable */ File e = b.directory();
        int n = b.command().size();
        //@ check c == b && d == f && m && e == f && n == 2;
    }

    public static void redirect(ProcessBuilder b, File f) {
        ProcessBuilder c = b.inheritIO().redirectInput(f).redirectOutput(f).redirectError(f);
        Object i = b.redirectInput();
        Object o = b.redirectOutput();
        Object e = b.redirectError();
        Object m = b.environment();
        //@ check c == b && m != null;
    }

    public static void redirects(ProcessBuilder b, File f) {
        ProcessBuilder.Redirect r = ProcessBuilder.Redirect.from(f);
        ProcessBuilder.Redirect w = ProcessBuilder.Redirect.to(f);
        ProcessBuilder.Redirect a = ProcessBuilder.Redirect.appendTo(f);
        /*@ nullable */ File g = r.file();
        boolean q = r.equals(r);
        int h = r.hashCode();
        //@ check r.type() == ProcessBuilder.Redirect.Type.READ && g == f && q;
        ProcessBuilder c = b.redirectInput(r).redirectOutput(w).redirectError(a);
        //@ check c == b;
    }

    public static void badInput(ProcessBuilder b, File f) {
        try {
            b.redirectInput(ProcessBuilder.Redirect.to(f));
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badOutput(ProcessBuilder b, File f) {
        try {
            b.redirectOutput(ProcessBuilder.Redirect.from(f));
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullCommand(/*@ nullable */ List<String> l) {
        //@ assume l == null;
        try {
            new ProcessBuilder(l);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void start(ProcessBuilder b) {
        //@ assume b.command().size() > 0;
        try {
            Process p = b.start();
            List<Process> l = ProcessBuilder.startPipeline(List.of(b));
            //@ check p != null;
        } catch (IOException | RuntimeException e) {
        }
    }

    public static void startNone() {
        try {
            new ProcessBuilder().start();
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        } catch (IOException | NullPointerException | UnsupportedOperationException e) {
        }
    }

    public static void wrong_directory(ProcessBuilder b, File f) {
        b.directory(f);
        //@ check b.directory() == null;
    }

    public static void wrong_redirect(File f) {
        ProcessBuilder.Redirect r = ProcessBuilder.Redirect.to(f);
        //@ check r.type() == ProcessBuilder.Redirect.Type.READ;
    }
}
