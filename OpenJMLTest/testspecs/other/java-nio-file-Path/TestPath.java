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
        more(Path.of("a", "b"), Path.of("b"));
        wrong_more_1(Path.of("a", "b"), Path.of("b"));
        wrong_more_2(Path.of("a", "b"), Path.of("b"));
        wrong_more_3(Path.of("a", "b"), Path.of("b"));
        wrong_more_4(Path.of("a", "b"), Path.of("b"));
        real(Path.of("."));
        wrong_real(Path.of("."));
        ofUri(java.net.URI.create("file:///a"));
        wrong_ofUri(java.net.URI.create("file:///a"));
        wrong_startsWith(Path.of("a"), Path.of("b"));
        wrong_equality(Path.of("a"), Path.of("b"));
        root(Path.of("/a/b"));
        parent(Path.of("/a/b/c"));
        noParent(Path.of("/"));
        prefixes(Path.of("a/b"), Path.of("a/b/c"));
        absolutePrefix(Path.of("/a/b"), Path.of("a"));
        normal(Path.of("a/../b"));
        absoluteSibling(Path.of("a/b"), Path.of("/c"));
        wrong_normal(Path.of("a/../b"));
        wrong_root(Path.of("a"));
        wrong_prefix(Path.of("a/b"), Path.of("b"));
        overrides(Path.of("a", "b"));
        watch(Path.of("."), FileSystems.getDefault().newWatchService());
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

    public static void more(Path p, Path q) throws Exception {
        boolean b = p.startsWith("a"), e = p.endsWith(q);
        //@ check e == p.endsWith(q);
        Path r = p.resolve("c");
        //@ check r != null;
        r = p.resolve(q);
        //@ check r != null;
        String s = p.toString();
        //@ check s != null;
    }

    public static void real(Path p) throws Exception {
        Path r = p.toRealPath();
        //@ check r.isAbsolute();
    }

    public static void ofUri(java.net.URI u) throws Exception {
        Path p = Path.of(u);
        //@ check p != null;
    }

    public static void wrong_more_1(Path p, Path q) throws Exception {
        boolean b = p.startsWith("a"), e = p.endsWith(q);
        //@ check e != p.endsWith(q);
    }

    public static void wrong_more_2(Path p, Path q) throws Exception {
        boolean b = p.startsWith("a"), e = p.endsWith(q);
        Path r = p.resolve("c");
        //@ check r == null;
    }

    public static void wrong_more_3(Path p, Path q) throws Exception {
        boolean b = p.startsWith("a"), e = p.endsWith(q);
        Path r = p.resolve("c");
        r = p.resolve(q);
        //@ check r == null;
    }

    public static void wrong_more_4(Path p, Path q) throws Exception {
        boolean b = p.startsWith("a"), e = p.endsWith(q);
        Path r = p.resolve("c");
        r = p.resolve(q);
        String s = p.toString();
        //@ check s == null;
    }

    public static void wrong_real(Path p) throws Exception {
        Path r = p.toRealPath();
        //@ check !r.isAbsolute();
    }

    public static void wrong_ofUri(java.net.URI u) throws Exception {
        Path p = Path.of(u);
        //@ check p == null;
    }

    public static void wrong_startsWith(Path p, Path q) throws Exception {
        boolean b = p.startsWith(q);
        //@ check b;
    }

    public static void wrong_equality(Path p, Path q) throws Exception {
        boolean b = p.equals(q);
        //@ check b;
    }

    public static void root(Path p) throws Exception {
        /*@ nullable */ Path r = p.getRoot();
        boolean a = p.isAbsolute();
        //@ check a ==> r != null;
        int n = r == null ? 0 : r.getNameCount();
        //@ check n == 0;
    }

    public static void parent(Path p) throws Exception {
        if (p.getNameCount() != 3) return;
        Path q = p.getParent();
        //@ check q != null;
        Path r = q.getParent();
        //@ check r != null;
        int m = q.getNameCount(), n = r.getNameCount();
        //@ check m == 2 & n == 1;
        boolean a = p.isAbsolute(), b = q.isAbsolute();
        //@ check a == b;
    }

    public static void noParent(Path p) throws Exception {
        if (p.getNameCount() != 0) return;
        /*@ nullable */ Path q = p.getParent();
        //@ check q == null;
    }

    public static void prefixes(Path p, Path q) throws Exception {
        if (q.getNameCount() <= p.getNameCount()) return;
        boolean a = p.startsWith(p), b = p.endsWith(p), c = p.startsWith(q), d = p.endsWith(q);
        //@ check a & b & !c & !d;
    }

    public static void absolutePrefix(Path p, Path q) throws Exception {
        if (!p.isAbsolute() || q.isAbsolute()) return;
        boolean a = p.startsWith(q), b = q.startsWith(p), c = q.endsWith(p);
        //@ check !a & !b & !c;
    }

    public static void normal(Path p) throws Exception {
        Path n = p.normalize();
        int i = p.getNameCount(), j = n.getNameCount();
        boolean a = p.isAbsolute(), b = n.isAbsolute(), c = p.toFile().isAbsolute();
        //@ check j <= i & a == b & a == c;
    }

    public static void absoluteSibling(Path p, Path q) throws Exception {
        if (!q.isAbsolute()) return;
        Path r = p.resolveSibling(q);
        //@ check r == q;
    }

    public static void wrong_normal(Path p) throws Exception {
        Path n = p.normalize();
        int i = p.getNameCount(), j = n.getNameCount();
        //@ check j == i;
    }

    public static void wrong_root(Path p) throws Exception {
        /*@ nullable */ Path r = p.getRoot();
        //@ check r != null;
    }

    public static void wrong_prefix(Path p, Path q) throws Exception {
        if (q.getNameCount() >= p.getNameCount()) return;
        boolean b = p.startsWith(q);
        //@ check b;
    }

    public static void overrides(Path p) throws Exception {
        int c = p.compareTo(p);
        int h = p.hashCode();
        int k = p.hashCode();
        java.util.Iterator<Path> i = p.iterator();
        //@ check c == 0 & h == k & i != null;
    }

    public static void watch(Path p, WatchService w) throws Exception {
        WatchKey k = p.register(w, StandardWatchEventKinds.ENTRY_CREATE);
        //@ check k != null;
        WatchKey j = p.register(w, new WatchEvent.Kind<?>[]{ StandardWatchEventKinds.ENTRY_DELETE }, new WatchEvent.Modifier[0]);
        //@ check j != null;
        //+RAC@ check j == k;
    }
}
