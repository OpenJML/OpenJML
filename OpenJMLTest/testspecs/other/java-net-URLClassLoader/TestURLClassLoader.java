import java.net.*;

public class TestURLClassLoader {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        make(new URL("file:/tmp/"));
        wrong_make_1(new URL("file:/tmp/"));
        wrong_make_2(new URL("file:/tmp/"));
        construct(new URL[]{ new URL("file:/tmp/") });
        wrong_construct_1(new URL[]{ new URL("file:/tmp/") });
        wrong_construct_2(new URL[]{ new URL("file:/tmp/") });
        makeWithParent(new URL[]{ new URL("file:/tmp/") });
        wrong_makeWithParent(new URL[]{ new URL("file:/tmp/") });
        find(new URLClassLoader(new URL[0]));
        wrong_find(new URLClassLoader(new URL[0]));
        callProtected(new MyLoader(new URL[0]), new URL("file:/tmp/"), new java.security.CodeSource(new URL("file:/tmp/"), new java.security.cert.Certificate[0]));
        wrong_callProtected_1(new MyLoader(new URL[0]), new URL("file:/tmp/"), new java.security.CodeSource(new URL("file:/tmp/"), new java.security.cert.Certificate[0]));
        wrong_callProtected_2(new MyLoader(new URL[0]), new URL("file:/tmp/"), new java.security.CodeSource(new URL("file:/tmp/"), new java.security.cert.Certificate[0]));
        findAll(new URLClassLoader(new URL[0]));
        wrong_findAll(new URLClassLoader(new URL[0]));
        System.out.println("DONE");
    }

    // Gives access to the protected methods
    static class MyLoader extends URLClassLoader {
        public MyLoader(URL[] urls) { super(urls); }

        public void add(URL u) { addURL(u); }

        public Class<?> find(String name) throws ClassNotFoundException { return findClass(name); }

        public Package define(String name, java.util.jar.Manifest m) { return definePackage(name, m, null); }

        public java.security.PermissionCollection permissions(java.security.CodeSource s) { return getPermissions(s); }
    }

    public static void make(URL u) throws java.io.IOException {
        URLClassLoader c = URLClassLoader.newInstance(new URL[]{ u });
        URL[] a = c.getURLs();
        //@ check a != null;
        //@ check \nonnullelements(a);
    }

    public static void wrong_make_1(URL u) throws java.io.IOException {
        URLClassLoader c = URLClassLoader.newInstance(new URL[]{ u });
        URL[] a = c.getURLs();
        //@ check a == null;
    }

    public static void wrong_make_2(URL u) throws java.io.IOException {
        URLClassLoader c = URLClassLoader.newInstance(new URL[]{ u });
        URL[] a = c.getURLs();
        //@ check !(\nonnullelements(a));
    }

    public static void construct(URL[] u) throws java.io.IOException {
        //@ assume \nonnullelements(u);
        URLClassLoader a = new URLClassLoader(u), b = new URLClassLoader(u, null), c = new URLClassLoader(u, null, null);
        //@ check a != b & b != c;
        URLClassLoader d = new URLClassLoader("a", u, null), e = new URLClassLoader("a", u, null, null);
        //@ check d != e;
    }

    public static void makeWithParent(URL[] u) throws java.io.IOException {
        //@ assume \nonnullelements(u);
        URLClassLoader f = URLClassLoader.newInstance(u, null), g = URLClassLoader.newInstance(u, null);
        //@ check f != g;
    }

    public static void find(URLClassLoader c) throws java.io.IOException {
        /*@ nullable */ URL u = c.findResource("nosuch");
        /*@ nullable */ java.io.InputStream s = c.getResourceAsStream("nosuch");
        c.close();
        //@ check c != null;
    }

    public static void callProtected(MyLoader c, URL u, java.security.CodeSource s) throws java.io.IOException {
        c.add(u);
        Package p = c.define("a", new java.util.jar.Manifest());
        //@ check p != null;
        java.security.PermissionCollection q = c.permissions(s);
        //@ check q != null;
        try {
            Class<?> k = c.find("nosuch");
        } catch (ClassNotFoundException e) { }
    }

    public static void wrong_construct_1(URL[] u) throws java.io.IOException {
        //@ assume \nonnullelements(u);
        URLClassLoader a = new URLClassLoader(u), b = new URLClassLoader(u, null), c = new URLClassLoader(u, null, null);
        //@ check !(a != b & b != c);
    }

    public static void wrong_construct_2(URL[] u) throws java.io.IOException {
        //@ assume \nonnullelements(u);
        URLClassLoader a = new URLClassLoader(u), b = new URLClassLoader(u, null), c = new URLClassLoader(u, null, null);
        URLClassLoader d = new URLClassLoader("a", u, null), e = new URLClassLoader("a", u, null, null);
        //@ check d == e;
    }

    public static void wrong_makeWithParent(URL[] u) throws java.io.IOException {
        //@ assume \nonnullelements(u);
        URLClassLoader f = URLClassLoader.newInstance(u, null), g = URLClassLoader.newInstance(u, null);
        //@ check f == g;
    }

    public static void wrong_find(URLClassLoader c) throws java.io.IOException {
        /*@ nullable */ URL u = c.findResource("nosuch");
        /*@ nullable */ java.io.InputStream s = c.getResourceAsStream("nosuch");
        c.close();
        //@ check c == null;
    }

    public static void wrong_callProtected_1(MyLoader c, URL u, java.security.CodeSource s) throws java.io.IOException {
        c.add(u);
        Package p = c.define("a", new java.util.jar.Manifest());
        //@ check p == null;
    }

    public static void wrong_callProtected_2(MyLoader c, URL u, java.security.CodeSource s) throws java.io.IOException {
        c.add(u);
        Package p = c.define("a", new java.util.jar.Manifest());
        java.security.PermissionCollection q = c.permissions(s);
        //@ check q == null;
    }

    public static void findAll(URLClassLoader c) throws java.io.IOException {
        java.util.Enumeration<URL> e = c.findResources("nosuch");
        //@ check e != null;
    }

    public static void wrong_findAll(URLClassLoader c) throws java.io.IOException {
        java.util.Enumeration<URL> e = c.findResources("nosuch");
        //@ check e == null;
    }
}
