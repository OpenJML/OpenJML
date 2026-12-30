import java.io.*;

public class TestFile {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        parents();
        nonnull();
        paths(new File("a"));
        query(new File("a"));
        listing(new File("a"));
        temporary();
        permissions(new File("no-such-file"));
        badPrefix();
        equality(new File("a"));
        wrong_length(new File("a"));
        wrong_list(new File("a"));
        wrong_equality(new File("a"));
        wrong_getParent();
        wrong_getParentFile();
        compare(new File("a"), new File("b"));
        wrong_compare(new File("a"), new File("b"));
        try {
            wrong_compareNull(new File("a"));
        } catch (NullPointerException e) {
            System.out.println("NullPointerException");
        }
        childOf(null);
        wrong_childOf(null);
        directories(make());
        wrong_directories_1(make());
        wrong_directories_2(make());
        temporaryIn(make());
        wrong_temporaryIn_1(make());
        wrong_temporaryIn_2(make());
        wrong_isAbsolute(new File("a"));
        wrong_exists(new File("nosuch"));
        wrong_toFile(new File("a"));
        absolute(new File("a/b"));
        absoluteParent(new File("a"), "b");
        nameLength(new File("a/b"));
        absolutePath(new File("a"));
        wrong_absolute(new File("a"));
        modified(File.createTempFile("TestFile", null), 5000);
        badTime(new File("a"), -1);
        wrong_modified(new File("no-such-file"), 5000);
        sameHash(new File("a"));
        url(new File("/a"));
        System.out.println("DONE");
    }

    // A new directory
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static File make() throws IOException {
        File d = java.nio.file.Files.createTempDirectory("jml").toFile();
        Runtime.getRuntime().addShutdownHook(new Thread(() -> { new File(d, "x").delete(); new File(d, "y/z").delete(); new File(d, "y").delete(); new File(d, "f").delete(); d.delete(); }));
        return d;
    }

    public static void parents() throws Exception {
        File f = new File("a/b");
        /*@ nullable */ String p = f.getParent();
        if (p != null) { int n = p.length(); }
        /*@ nullable */ File q = f.getParentFile();
        if (q != null) { String s = q.getPath(); }
    }

    public static void nonnull() throws Exception {
        File f = new File((String)null, "a");
        String n = f.getName();
        String p = f.getPath();
        String s = f.getAbsolutePath();
        File g = f.getAbsoluteFile();
    }

    public static void wrong_getParent() throws Exception {
        /*@ nullable */ String p = new File("a").getParent();
        //@ check p != null;
    }

    public static void wrong_getParentFile() throws Exception {
        /*@ nullable */ File p = new File("a").getParentFile();
        //@ check p != null;
    }

    // compareTo (Specs #31)
    public static void compare(File f, File g) {
        int i = f.compareTo(f);
        //@ check i == 0;
        i = f.compareTo(g);
    }

    public static void wrong_compare(File f, File g) {
        int i = f.compareTo(g);
        //@ check i == 0;
    }

    public static void wrong_compareNull(File f) {
        int i = f.compareTo(null);
    }

    public static void paths(File f) throws Exception {
        String s = f.toString();
        //@ check s == f.getPath();
        boolean b = f.isAbsolute();
        //@ check b == f.isAbsolute();
        String c = f.getCanonicalPath();
        File g = f.getCanonicalFile();
        java.net.URI u = f.toURI();
        java.nio.file.Path p = f.toPath();
        //@ check c != null & g != null & u != null & p != null;
        File h = new File(u);
    }

    public static void query(File f) throws Exception {
        long n = f.length();
        //@ check n >= 0;
        n = f.lastModified();
        n = f.getTotalSpace();
        n = f.getFreeSpace();
        n = f.getUsableSpace();
        boolean b = f.canRead() | f.canWrite() | f.canExecute() | f.exists() | f.isDirectory() | f.isFile() | f.isHidden();
        String p = f.getPath();
        //@ check p == f.getPath();
    }

    public static void listing(File f) throws Exception {
        File /*@ nullable */ [] a = f.listFiles();
        if (a != null && a.length > 0) { String s = a[0].getPath(); }
        a = f.listFiles((FileFilter) null);
        if (a != null && a.length > 0) { String s = a[0].getPath(); }
        String /*@ nullable */ [] b = f.list();
        if (b != null && b.length > 0) { int n = b[0].length(); }
        File /*@ nullable */ [] r = File.listRoots();
        if (r != null && r.length > 0) { String s = r[0].getPath(); }
    }

    public static void temporary() throws Exception {
        File f = File.createTempFile("abc", null);
        //@ check f != null;
        String p = f.getPath();
        boolean b = f.setLastModified(0) | f.setReadable(true) | f.setWritable(true, true) | f.setExecutable(false);
        b = f.renameTo(f);
        //@ check p == f.getPath();
        b = f.delete();
    }

    public static void permissions(File f) throws Exception {
        boolean b = f.setReadOnly() | f.setReadable(true, false) | f.setWritable(true) | f.setExecutable(true, false);
        b = f.delete();
    }

    public static void badPrefix() throws Exception {
        boolean thrown = false;
        try { File.createTempFile("ab", null); } catch (IllegalArgumentException e) { thrown = true; } catch (IOException e) { }
        //@ check thrown;
    }

    public static void equality(File f) throws Exception {
        boolean b = f.equals(f);
        //@ check b;
        boolean c = f.equals("a");
        //@ check !c;
    }

    public static void wrong_length(File f) throws Exception {
        long n = f.length();
        //@ check n > 0;
    }

    public static void wrong_list(File f) throws Exception {
        String /*@ nullable */ [] a = f.list();
        //@ check a != null;
    }

    public static void wrong_equality(File f) throws Exception {
        boolean b = f.equals(f);
        //@ check !b;
    }

    public static void childOf(/*@ nullable */ File p) throws Exception {
        File f = new File(p, "a");
        String s = f.getName();
        //@ check s != null;
    }

    public static void directories(File d) throws Exception {
        File f = new File(d, "x"), g = new File(new File(d, "y"), "z");
        boolean a = f.mkdir(), b = g.mkdirs(), c = new File(d, "f").createNewFile();
        String /*@ nullable */ [] n = d.list((FilenameFilter)null);
        if (n == null) return;
        //@ check \nonnullelements(n);
        File /*@ nullable */ [] l = d.listFiles((FilenameFilter)null);
        if (l == null) return;
        //@ check \nonnullelements(l);
        new File(d, "f").delete();
    }

    public static void temporaryIn(File d) throws Exception {
        File f = File.createTempFile("abc", null, d), g = File.createTempFile("abc", null, null);
        f.deleteOnExit();
        g.deleteOnExit();
        //@ check f != g;
        boolean thrown = false;
        try { File.createTempFile("ab", null, d); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_childOf(/*@ nullable */ File p) throws Exception {
        File f = new File(p, "a");
        String s = f.getName();
        //@ check s == null;
    }

    public static void wrong_directories_1(File d) throws Exception {
        File f = new File(d, "x"), g = new File(new File(d, "y"), "z");
        boolean a = f.mkdir(), b = g.mkdirs(), c = new File(d, "f").createNewFile();
        String /*@ nullable */ [] n = d.list((FilenameFilter)null);
        if (n == null) return;
        //@ check !(\nonnullelements(n));
    }

    public static void wrong_directories_2(File d) throws Exception {
        File f = new File(d, "x"), g = new File(new File(d, "y"), "z");
        boolean a = f.mkdir(), b = g.mkdirs(), c = new File(d, "f").createNewFile();
        String /*@ nullable */ [] n = d.list((FilenameFilter)null);
        if (n == null) return;
        File /*@ nullable */ [] l = d.listFiles((FilenameFilter)null);
        if (l == null) return;
        //@ check !(\nonnullelements(l));
    }

    public static void wrong_temporaryIn_1(File d) throws Exception {
        File f = File.createTempFile("abc", null, d), g = File.createTempFile("abc", null, null);
        f.deleteOnExit();
        g.deleteOnExit();
        //@ check f == g;
    }

    public static void wrong_temporaryIn_2(File d) throws Exception {
        File f = File.createTempFile("abc", null, d), g = File.createTempFile("abc", null, null);
        f.deleteOnExit();
        g.deleteOnExit();
        boolean thrown = false;
        try { File.createTempFile("ab", null, d); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_isAbsolute(File f) throws Exception {
        boolean b = f.isAbsolute();
        //@ check b;
    }

    public static void wrong_exists(File f) throws Exception {
        boolean b = f.exists();
        //@ check b;
    }

    public static void wrong_toFile(File f) throws Exception {
        File g = f.toPath().toFile();
        //@ check g == f;
    }

    public static void absolute(File f) throws Exception {
        File a = f.getAbsoluteFile();
        boolean b = a.isAbsolute();
        String p = a.getPath(), q = a.getAbsolutePath();
        //@ check b & p.equals(q);
        File c = f.getCanonicalFile();
        boolean d = c.isAbsolute();
        //@ check d;
    }

    public static void absoluteParent(File f, String s) throws Exception {
        File a = f.getAbsoluteFile(), c = new File(a, s);
        boolean b = c.isAbsolute();
        //@ check b;
    }

    public static void nameLength(File f) throws Exception {
        String n = f.getName(), p = f.getPath();
        //@ check n.length() <= p.length();
    }

    public static void absolutePath(File f) throws Exception {
        boolean a = f.isAbsolute(), b = f.toPath().isAbsolute();
        //@ check a == b;
    }

    public static void wrong_absolute(File f) throws Exception {
        boolean a = f.isAbsolute();
        //@ check a;
    }

    public static void modified(File f, long t) throws Exception {
        if (t < 0) return;
        f.deleteOnExit();
        boolean b = f.setLastModified(t);
        long l = f.lastModified();
        //@ check b | !b;
    }

    public static void badTime(File f, long t) throws Exception {
        if (t >= 0) return;
        boolean x = false;
        try { boolean b = f.setLastModified(t); } catch (IllegalArgumentException e) { x = true; }
        //@ check x;
    }

    public static void wrong_modified(File f, long t) throws Exception {
        if (t < 0) return;
        boolean b = f.setLastModified(t);
        long l = f.lastModified();
        //@ check l == t;
    }

    public static void sameHash(File x) throws Exception {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }

    public static void url(File f) throws Exception {
        try {
            java.net.URL u = f.toURL();
            //@ check u != null;
            //+RAC@ check u.getPath().equals("/a");
        } catch (java.net.MalformedURLException e) { }
    }
}
