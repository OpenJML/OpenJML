import java.nio.file.*;

public class TestPath {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        guarded();
        names(Path.of("a", "b"));
        absolute(Path.of("a"));
        combine(Path.of("a"), Path.of("b"));
        equality(Path.of("a"));
        badIndex(Path.of("a"));
        wrong_names(Path.of("a"));
        wrong_absolute(Path.of("a"));
        wrong_badIndex(Path.of("a"));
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

    public static void names(Path p) throws Exception {
        int n = p.getNameCount();
        //@ check n >= 0;
        if (n > 1) {
            Path q = p.getName(1);
            //@ check q.getNameCount() == 1;
            //@ check !q.isAbsolute();
            Path r = p.subpath(0, 2);
            //@ check r.getNameCount() == 2;
            /*@ nullable */ Path f = p.getFileName();
            //@ check f != null;
        }
        FileSystem s = p.getFileSystem();
        //@ check s == p.getFileSystem();
        java.io.File g = p.toFile();
        java.net.URI u = p.toUri();
        //@ check g != null & u != null;
    }

    public static void absolute(Path p) throws Exception {
        Path a = p.toAbsolutePath();
        //@ check a.isAbsolute();
        Path b = a.toAbsolutePath();
        //@ check a == b;
    }

    public static void combine(Path p, Path q) throws Exception {
        Path r = p.resolveSibling(q), s = p.resolveSibling("x"), t = p.relativize(q);
        //@ check r != null & s != null & t != null;
        boolean b = p.startsWith(q) | p.endsWith("b");
    }

    public static void equality(Path p) throws Exception {
        boolean b = p.equals(p);
        //@ check b;
        boolean c = p.equals(null);
        //@ check !c;
        boolean d = p.equals("a");
        //@ check !d;
    }

    public static void badIndex(Path p) throws Exception {
        boolean thrown = false;
        try { p.getName(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_names(Path p) throws Exception {
        int n = p.getNameCount();
        //@ check n < 0;
    }

    public static void wrong_absolute(Path p) throws Exception {
        Path a = p.toAbsolutePath();
        //@ check !a.isAbsolute();
    }

    public static void wrong_badIndex(Path p) throws Exception {
        boolean thrown = false;
        try { p.getName(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }
}
