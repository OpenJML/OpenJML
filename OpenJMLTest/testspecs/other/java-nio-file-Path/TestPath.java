import java.nio.file.*;

public class TestPath {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        guarded();
        wrong_getParent();
        wrong_getRoot();
        wrong_getFileName();
        System.out.println("DONE");
    }

    public static void guarded() throws Exception {
        Path p = Paths.get("a", "b");
        /*@ nullable */ Path q = p.getParent();
        if (q != null) { boolean b = q.isAbsolute(); }
        /*@ nullable */ Path r = p.getRoot();
        if (r != null) { boolean b = r.isAbsolute(); }
        /*@ nullable */ Path f = p.getFileName();
        if (f != null) { int n = f.getNameCount(); }
        Path m = p.normalize();
    }

    public static void wrong_getParent() throws Exception {
        /*@ nullable */ Path p = Paths.get("a").getParent();
        //@ check p != null;
    }

    public static void wrong_getRoot() throws Exception {
        /*@ nullable */ Path p = Paths.get("a").getRoot();
        //@ check p != null;
    }

    public static void wrong_getFileName() throws Exception {
        /*@ nullable */ Path p = Paths.get("/").getFileName();
        //@ check p != null;
    }
}
