import java.net.*;

public class TestURL {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        parts();
        wrong_parts_1();
        wrong_parts_2();
        wrong_parts_3();
        wrong_parts_4();
        wrong_parts_5();
        nullables(new URL("http://a.b/c"));
        wrong_nullables_1(new URL("http://a.b/c"));
        wrong_nullables_2(new URL("http://a.b/c"));
        badPort();
        wrong_badPort();
        convert(URI.create("http://a.b/c"));
        wrong_convert_1(URI.create("http://a.b/c"));
        wrong_convert_2(URI.create("http://a.b/c"));
        equality(new URL("http://127.0.0.1/c"));
        wrong_equality_1(new URL("http://127.0.0.1/c"));
        wrong_equality_2(new URL("http://127.0.0.1/c"));
        wrong_equality_3(new URL("http://127.0.0.1/c"));
        nullProxy(new URL("http://a.b/c"));
        wrong_nullProxy(new URL("http://a.b/c"));
        open(file());
        wrong_open_1(file());
        wrong_open_2(file());
        content(file(), new Class<?>[]{ String.class });
        wrong_content(file(), new Class<?>[]{ String.class });
        sameFile(file(), file());
        wrong_sameFile(file(), file());
        sameHash(new URL("http://127.0.0.1/c"));
        oldConstructors(new URL("http://a.b/c"));
        System.out.println("DONE");
    }

    // The URL of a new file
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static URL file() throws java.io.IOException {
        java.io.File f = java.io.File.createTempFile("test", ".txt");
        f.deleteOnExit();
        return f.toURI().toURL();
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws Exception {
        factory(null);
        wrong_factory(null);
    }

    public static void parts() throws Exception {
        URL u = new URL("http", "a.b", 80, "/f?q");
        //@ check u.getPort() == 80;
        String p = u.getProtocol(), f = u.getFile();
        //@ check p == u.getProtocol();
        //@ check f == u.getFile();
        URL v = new URL("http", "a.b", "/f");
        //@ check v.getPort() == -1;
        int d = v.getDefaultPort();
        //@ check d >= -1;
    }

    public static void nullables(URL u) throws Exception {
        /*@ nullable */ String q = u.getQuery(), r = u.getRef(), h = u.getHost(), i = u.getUserInfo(), a = u.getAuthority(), p = u.getPath();
        //@ check q == u.getQuery();
        //@ check h == u.getHost();
    }

    public static void badPort() throws Exception {
        boolean thrown = false;
        try { new URL("http", "a.b", -2, "/f"); } catch (MalformedURLException e) { thrown = true; }
        //@ check thrown;
    }

    public static void convert(URI i) throws Exception {
        URL u = URL.of(i, null);
        URI j = u.toURI();
        //@ check j != null;
        String s = u.toString(), t = u.toExternalForm();
        //@ check s != null & t != null;
    }

    public static void equality(URL u) throws Exception {
        boolean b = u.equals(null);
        //@ check !b;
        boolean c = u.equals("x");
        //@ check !c;
        boolean d = u.equals(u);
        //@ check d;
    }

    public static void nullProxy(URL u) throws Exception {
        boolean thrown = false;
        try { u.openConnection(null); } catch (IllegalArgumentException e) { thrown = true; } catch (UnsupportedOperationException | java.io.IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_parts_1() throws Exception {
        URL u = new URL("http", "a.b", 80, "/f?q");
        //@ check u.getPort() != 80;
    }

    public static void wrong_parts_2() throws Exception {
        URL u = new URL("http", "a.b", 80, "/f?q");
        String p = u.getProtocol(), f = u.getFile();
        //@ check p != u.getProtocol();
    }

    public static void wrong_parts_3() throws Exception {
        URL u = new URL("http", "a.b", 80, "/f?q");
        String p = u.getProtocol(), f = u.getFile();
        //@ check f != u.getFile();
    }

    public static void wrong_parts_4() throws Exception {
        URL u = new URL("http", "a.b", 80, "/f?q");
        String p = u.getProtocol(), f = u.getFile();
        URL v = new URL("http", "a.b", "/f");
        //@ check v.getPort() != -1;
    }

    public static void wrong_parts_5() throws Exception {
        URL u = new URL("http", "a.b", 80, "/f?q");
        String p = u.getProtocol(), f = u.getFile();
        URL v = new URL("http", "a.b", "/f");
        int d = v.getDefaultPort();
        //@ check !(d >= -1);
    }

    public static void wrong_nullables_1(URL u) throws Exception {
        /*@ nullable */ String q = u.getQuery(), r = u.getRef(), h = u.getHost(), i = u.getUserInfo(), a = u.getAuthority(), p = u.getPath();
        //@ check q != u.getQuery();
    }

    public static void wrong_nullables_2(URL u) throws Exception {
        /*@ nullable */ String q = u.getQuery(), r = u.getRef(), h = u.getHost(), i = u.getUserInfo(), a = u.getAuthority(), p = u.getPath();
        //@ check h != u.getHost();
    }

    public static void wrong_badPort() throws Exception {
        boolean thrown = false;
        try { new URL("http", "a.b", -2, "/f"); } catch (MalformedURLException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_convert_1(URI i) throws Exception {
        URL u = URL.of(i, null);
        URI j = u.toURI();
        //@ check j == null;
    }

    public static void wrong_convert_2(URI i) throws Exception {
        URL u = URL.of(i, null);
        URI j = u.toURI();
        String s = u.toString(), t = u.toExternalForm();
        //@ check !(s != null & t != null);
    }

    public static void wrong_equality_1(URL u) throws Exception {
        boolean b = u.equals(null);
        //@ check b;
    }

    public static void wrong_equality_2(URL u) throws Exception {
        boolean b = u.equals(null);
        boolean c = u.equals("x");
        //@ check c;
    }

    public static void wrong_equality_3(URL u) throws Exception {
        boolean b = u.equals(null);
        boolean c = u.equals("x");
        boolean d = u.equals(u);
        //@ check !d;
    }

    public static void wrong_nullProxy(URL u) throws Exception {
        boolean thrown = false;
        try { u.openConnection(null); } catch (IllegalArgumentException e) { thrown = true; } catch (UnsupportedOperationException | java.io.IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void open(URL u) throws Exception {
        URLConnection c = u.openConnection();
        //@ check c != null;
        java.io.InputStream s = u.openStream();
        //@ check s != null;
        s.close();
    }

    public static void content(URL u, Class<?>[] k) throws Exception {
        /*@ nullable */ Object o = u.getContent();
        o = u.getContent(k);
        //@ check u != null;
    }

    public static void sameFile(URL u, URL v) throws Exception {
        boolean b = u.sameFile(v);
        //@ check u != null;
    }

    public static void factory(URLStreamHandlerFactory f) throws Exception {
        URL.setURLStreamHandlerFactory(f);
        //@ check f != null;
    }

    public static void wrong_open_1(URL u) throws Exception {
        URLConnection c = u.openConnection();
        //@ check c == null;
    }

    public static void wrong_open_2(URL u) throws Exception {
        URLConnection c = u.openConnection();
        java.io.InputStream s = u.openStream();
        //@ check s == null;
    }

    public static void wrong_content(URL u, Class<?>[] k) throws Exception {
        /*@ nullable */ Object o = u.getContent();
        o = u.getContent(k);
        //@ check u == null;
    }

    public static void wrong_sameFile(URL u, URL v) throws Exception {
        boolean b = u.sameFile(v);
        //@ check u == null;
    }

    public static void wrong_factory(URLStreamHandlerFactory f) throws Exception {
        URL.setURLStreamHandlerFactory(f);
        //@ check f == null;
    }

    public static void sameHash(URL x) throws Exception {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }

    public static void oldConstructors(URL c) throws Exception {
        URL u = new URL("http", "a.b", 80, "/d", null);
        URL v = new URL(c, "e");
        URL w = new URL(c, "f", null);
        //@ check u != c & v != c & w != c;
    }
}
