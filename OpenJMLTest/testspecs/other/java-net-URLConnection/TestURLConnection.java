import java.net.*;

public class TestURLConnection {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        timeouts(new URL("http://a.b/c").openConnection());
        wrong_timeouts_1(new URL("http://a.b/c").openConnection());
        wrong_timeouts_2(new URL("http://a.b/c").openConnection());
        wrong_badTimeout(new URL("http://a.b/c").openConnection());
        options(new URL("http://a.b/c").openConnection());
        wrong_options_1(new URL("http://a.b/c").openConnection());
        wrong_options_2(new URL("http://a.b/c").openConnection());
        wrong_options_3(new URL("http://a.b/c").openConnection());
        wrong_options_4(new URL("http://a.b/c").openConnection());
        wrong_options_5(new URL("http://a.b/c").openConnection());
        wrong_options_6(new URL("http://a.b/c").openConnection());
        properties(new URL("http://a.b/c").openConnection());
        wrong_properties(new URL("http://a.b/c").openConnection());
        defaults(new URL("http://a.b/c").openConnection());
        wrong_defaults_1(new URL("http://a.b/c").openConnection());
        wrong_defaults_2(new URL("http://a.b/c").openConnection());
        connect(file());
        wrong_connect_1(file());
        wrong_connect_2(file());
        wrong_connect_3(file());
        output(new URL("http://a.b/c"));
        wrong_output(new URL("http://a.b/c"));
        headers(file());
        wrong_headers(file());
        lengths(file());
        wrong_lengths(file());
        content(file(), file(), new Class<?>[]{ String.class });
        wrong_content(file(), file(), new Class<?>[]{ String.class });
        protocolDefaults();
        wrong_protocolDefaults();
        guess(new java.io.ByteArrayInputStream(new byte[4]));
        wrong_guess(new java.io.ByteArrayInputStream(new byte[4]));
        defaultProperty("a");
        getSetConnectTimeout(new URL("file:/a").openConnection(), 1, 2);
        getSetReadTimeout(new URL("file:/a").openConnection(), 1, 2);
        getSetUseCaches(new URL("file:/a").openConnection(), true, false);
        getSetDoInput(new URL("file:/a").openConnection(), true, false);
        getSetDoOutput(new URL("file:/a").openConnection(), true, false);
        getSetAllowUserInteraction(new URL("file:/a").openConnection(), true, false);
        getSetIfModifiedSince(new URL("file:/a").openConnection(), 1, 2);
        getSetDefaultUseCaches(new URL("file:/a").openConnection(), false, true);
        badTimeout(new URL("file:/a").openConnection(), -1);
        setWhenConnected(connected(), true);
        propertiesWhenConnected(connected(), "a");
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static URLConnection connected() throws java.io.IOException {
        java.io.File f = java.io.File.createTempFile("TestURLConnection", null);
        f.deleteOnExit();
        URLConnection c = f.toURI().toURL().openConnection();
        c.connect();
        return c;
    }

    static class MyConnection extends URLConnection {
        //@ public normal_behavior
        //-RAC@   ensures !connected & url == u;
        public MyConnection(URL u) { super(u); }

        public void connect() { connected = true; }
    }

    // A connection to a new file
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static URLConnection file() throws java.io.IOException {
        java.io.File f = java.io.File.createTempFile("test", ".txt");
        f.deleteOnExit();
        return f.toURI().toURL().openConnection();
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws java.io.IOException {
        factory(null);
        wrong_factory(null);
    }

    public static void timeouts(URLConnection c) throws java.io.IOException {
        c.setConnectTimeout(5);
        c.setReadTimeout(7);
        //@ check c.getConnectTimeout() == 5;
        //@ check c.getReadTimeout() == 7;
    }

    public static void options(URLConnection c) throws java.io.IOException {
        //-RAC@ assume !c.connected;
        c.setDoOutput(true);
        c.setDoInput(false);
        c.setUseCaches(false);
        c.setIfModifiedSince(9);
        c.setAllowUserInteraction(true);
        //@ check c.getDoOutput();
        //@ check !c.getDoInput();
        //@ check !c.getUseCaches();
        //@ check c.getIfModifiedSince() == 9;
        //@ check c.getAllowUserInteraction();
        URL u = c.getURL();
        //@ check u == c.getURL();
    }

    public static void properties(URLConnection c) throws java.io.IOException {
        //-RAC@ assume !c.connected;
        c.setRequestProperty("a", "b");
        c.addRequestProperty("a", null);
        /*@ nullable */ String s = c.getRequestProperty("a");
        java.util.Map<String,java.util.List<String>> m = c.getRequestProperties();
        //@ check m != null;
    }

    public static void defaults(URLConnection c) throws java.io.IOException {
        boolean b = URLConnection.getDefaultAllowUserInteraction();
        URLConnection.setDefaultAllowUserInteraction(!b);
        //@ check URLConnection.getDefaultAllowUserInteraction() != b;
        c.setDefaultUseCaches(false);
        //@ check !c.getDefaultUseCaches();
        /*@ nullable */ String t = URLConnection.guessContentTypeFromName("a.txt");
    }

    public static void wrong_timeouts_1(URLConnection c) throws java.io.IOException {
        c.setConnectTimeout(5);
        c.setReadTimeout(7);
        //@ check c.getConnectTimeout() != 5;
    }

    public static void wrong_timeouts_2(URLConnection c) throws java.io.IOException {
        c.setConnectTimeout(5);
        c.setReadTimeout(7);
        //@ check c.getReadTimeout() != 7;
    }

    public static void wrong_badTimeout(URLConnection c) throws java.io.IOException {
        boolean thrown = false;
        try { c.setReadTimeout(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_options_1(URLConnection c) throws java.io.IOException {
        //-RAC@ assume !c.connected;
        c.setDoOutput(true);
        c.setDoInput(false);
        c.setUseCaches(false);
        c.setIfModifiedSince(9);
        c.setAllowUserInteraction(true);
        //@ check !c.getDoOutput();
    }

    public static void wrong_options_2(URLConnection c) throws java.io.IOException {
        //-RAC@ assume !c.connected;
        c.setDoOutput(true);
        c.setDoInput(false);
        c.setUseCaches(false);
        c.setIfModifiedSince(9);
        c.setAllowUserInteraction(true);
        //@ check c.getDoInput();
    }

    public static void wrong_options_3(URLConnection c) throws java.io.IOException {
        //-RAC@ assume !c.connected;
        c.setDoOutput(true);
        c.setDoInput(false);
        c.setUseCaches(false);
        c.setIfModifiedSince(9);
        c.setAllowUserInteraction(true);
        //@ check c.getUseCaches();
    }

    public static void wrong_options_4(URLConnection c) throws java.io.IOException {
        //-RAC@ assume !c.connected;
        c.setDoOutput(true);
        c.setDoInput(false);
        c.setUseCaches(false);
        c.setIfModifiedSince(9);
        c.setAllowUserInteraction(true);
        //@ check c.getIfModifiedSince() != 9;
    }

    public static void wrong_options_5(URLConnection c) throws java.io.IOException {
        //-RAC@ assume !c.connected;
        c.setDoOutput(true);
        c.setDoInput(false);
        c.setUseCaches(false);
        c.setIfModifiedSince(9);
        c.setAllowUserInteraction(true);
        //@ check !c.getAllowUserInteraction();
    }

    public static void wrong_options_6(URLConnection c) throws java.io.IOException {
        //-RAC@ assume !c.connected;
        c.setDoOutput(true);
        c.setDoInput(false);
        c.setUseCaches(false);
        c.setIfModifiedSince(9);
        c.setAllowUserInteraction(true);
        URL u = c.getURL();
        //@ check u != c.getURL();
    }

    public static void wrong_properties(URLConnection c) throws java.io.IOException {
        //-RAC@ assume !c.connected;
        c.setRequestProperty("a", "b");
        c.addRequestProperty("a", null);
        /*@ nullable */ String s = c.getRequestProperty("a");
        java.util.Map<String,java.util.List<String>> m = c.getRequestProperties();
        //@ check m == null;
    }

    public static void wrong_defaults_1(URLConnection c) throws java.io.IOException {
        boolean b = URLConnection.getDefaultAllowUserInteraction();
        URLConnection.setDefaultAllowUserInteraction(!b);
        //@ check URLConnection.getDefaultAllowUserInteraction() == b;
    }

    public static void wrong_defaults_2(URLConnection c) throws java.io.IOException {
        boolean b = URLConnection.getDefaultAllowUserInteraction();
        URLConnection.setDefaultAllowUserInteraction(!b);
        c.setDefaultUseCaches(false);
        //@ check c.getDefaultUseCaches();
    }

    public static void connect(URLConnection c) throws java.io.IOException {
        c.connect();
        //-RAC@ check c.connected;
        java.io.InputStream i = c.getInputStream();
        //@ check i != null;
        i.close();
        String s = c.toString();
        //@ check s != null;
        /*@ nullable */ java.security.Permission p = c.getPermission();
    }

    public static void output(URL u) throws java.io.IOException {
        MyConnection c = new MyConnection(u);
        //-RAC@ check !c.connected & c.url == u;
        try {
            java.io.OutputStream o = c.getOutputStream();
        } catch (java.io.IOException e) { }
    }

    public static void headers(URLConnection c) throws java.io.IOException {
        /*@ nullable */ String s = c.getHeaderField("content-type"), t = c.getHeaderField(0), k = c.getHeaderFieldKey(0);
        int i = c.getHeaderFieldInt("a", 5);
        long l = c.getHeaderFieldLong("a", 5), d = c.getHeaderFieldDate("a", 5);
        java.util.Map<String,java.util.List<String>> m = c.getHeaderFields();
        //@ check m != null;
    }

    public static void lengths(URLConnection c) throws java.io.IOException {
        int n = c.getContentLength();
        long m = c.getContentLengthLong(), e = c.getExpiration(), d = c.getDate(), l = c.getLastModified();
        /*@ nullable */ String t = c.getContentType(), k = c.getContentEncoding();
        //@ check c != null;
    }

    public static void content(URLConnection c, URLConnection d, Class<?>[] k) throws java.io.IOException {
        /*@ nullable */ Object o = c.getContent();
        o = d.getContent(k);
        //@ check d != null;
    }

    public static void protocolDefaults() throws java.io.IOException {
        URLConnection.setDefaultUseCaches("jar", false);
        boolean b = URLConnection.getDefaultUseCaches("jar");
        FileNameMap m = URLConnection.getFileNameMap();
        //@ check m != null;
        URLConnection.setFileNameMap(m);
    }

    public static void guess(java.io.InputStream i) throws java.io.IOException {
        /*@ nullable */ String s = URLConnection.guessContentTypeFromStream(i);
        //@ check i != null;
    }

    public static void factory(ContentHandlerFactory f) throws java.io.IOException {
        URLConnection.setContentHandlerFactory(f);
        //@ check f != null;
    }

    public static void wrong_connect_1(URLConnection c) throws java.io.IOException {
        c.connect();
        //-RAC@ check !c.connected;
    }

    public static void wrong_connect_2(URLConnection c) throws java.io.IOException {
        c.connect();
        java.io.InputStream i = c.getInputStream();
        //@ check i == null;
    }

    public static void wrong_connect_3(URLConnection c) throws java.io.IOException {
        c.connect();
        java.io.InputStream i = c.getInputStream();
        i.close();
        String s = c.toString();
        //@ check s == null;
    }

    public static void wrong_output(URL u) throws java.io.IOException {
        MyConnection c = new MyConnection(u);
        //-RAC@ check !(!c.connected & c.url == u);
        try {
            java.io.OutputStream o = c.getOutputStream();
        } catch (java.io.IOException e) { }
    }

    public static void wrong_headers(URLConnection c) throws java.io.IOException {
        /*@ nullable */ String s = c.getHeaderField("content-type"), t = c.getHeaderField(0), k = c.getHeaderFieldKey(0);
        int i = c.getHeaderFieldInt("a", 5);
        long l = c.getHeaderFieldLong("a", 5), d = c.getHeaderFieldDate("a", 5);
        java.util.Map<String,java.util.List<String>> m = c.getHeaderFields();
        //@ check m == null;
    }

    public static void wrong_lengths(URLConnection c) throws java.io.IOException {
        int n = c.getContentLength();
        long m = c.getContentLengthLong(), e = c.getExpiration(), d = c.getDate(), l = c.getLastModified();
        /*@ nullable */ String t = c.getContentType(), k = c.getContentEncoding();
        //@ check c == null;
    }

    public static void wrong_content(URLConnection c, URLConnection d, Class<?>[] k) throws java.io.IOException {
        /*@ nullable */ Object o = c.getContent();
        o = d.getContent(k);
        //@ check d == null;
    }

    public static void wrong_protocolDefaults() throws java.io.IOException {
        URLConnection.setDefaultUseCaches("jar", false);
        boolean b = URLConnection.getDefaultUseCaches("jar");
        FileNameMap m = URLConnection.getFileNameMap();
        //@ check m == null;
        URLConnection.setFileNameMap(m);
    }

    public static void wrong_guess(java.io.InputStream i) throws java.io.IOException {
        /*@ nullable */ String s = URLConnection.guessContentTypeFromStream(i);
        //@ check i == null;
    }

    public static void wrong_factory(ContentHandlerFactory f) throws java.io.IOException {
        URLConnection.setContentHandlerFactory(f);
        //@ check f == null;
    }

    public static void defaultProperty(String k) throws java.io.IOException {
        /*@ nullable */ String a = URLConnection.getDefaultRequestProperty(k);
        URLConnection.setDefaultRequestProperty(k, "b");
        /*@ nullable */ String b = URLConnection.getDefaultRequestProperty(k);
        //@ check a == null & b == null;
    }

    public static void getSetConnectTimeout(URLConnection x, int a, int b) throws java.io.IOException {
        if (a < 0 || b < 0) return;
        int p = x.getConnectTimeout();
        x.setConnectTimeout(a);
        int q = x.getConnectTimeout();
        x.setConnectTimeout(b);
        int r = x.getConnectTimeout();
        x.setConnectTimeout(q);
        int s = x.getConnectTimeout();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetReadTimeout(URLConnection x, int a, int b) throws java.io.IOException {
        if (a < 0 || b < 0) return;
        int p = x.getReadTimeout();
        x.setReadTimeout(a);
        int q = x.getReadTimeout();
        x.setReadTimeout(b);
        int r = x.getReadTimeout();
        x.setReadTimeout(q);
        int s = x.getReadTimeout();
        //@ check q == a & r == b & s == a;
    }

    //-RAC@ requires !x.connected;
    public static void getSetUseCaches(URLConnection x, boolean a, boolean b) throws java.io.IOException {
        boolean p = x.getUseCaches();
        x.setUseCaches(a);
        boolean q = x.getUseCaches();
        x.setUseCaches(b);
        boolean r = x.getUseCaches();
        x.setUseCaches(q);
        boolean s = x.getUseCaches();
        //@ check q == a & r == b & s == a;
    }

    //-RAC@ requires !x.connected;
    public static void getSetDoInput(URLConnection x, boolean a, boolean b) throws java.io.IOException {
        boolean p = x.getDoInput();
        x.setDoInput(a);
        boolean q = x.getDoInput();
        x.setDoInput(b);
        boolean r = x.getDoInput();
        x.setDoInput(q);
        boolean s = x.getDoInput();
        //@ check q == a & r == b & s == a;
    }

    //-RAC@ requires !x.connected;
    public static void getSetDoOutput(URLConnection x, boolean a, boolean b) throws java.io.IOException {
        boolean p = x.getDoOutput();
        x.setDoOutput(a);
        boolean q = x.getDoOutput();
        x.setDoOutput(b);
        boolean r = x.getDoOutput();
        x.setDoOutput(q);
        boolean s = x.getDoOutput();
        //@ check q == a & r == b & s == a;
    }

    //-RAC@ requires !x.connected;
    public static void getSetAllowUserInteraction(URLConnection x, boolean a, boolean b) throws java.io.IOException {
        boolean p = x.getAllowUserInteraction();
        x.setAllowUserInteraction(a);
        boolean q = x.getAllowUserInteraction();
        x.setAllowUserInteraction(b);
        boolean r = x.getAllowUserInteraction();
        x.setAllowUserInteraction(q);
        boolean s = x.getAllowUserInteraction();
        //@ check q == a & r == b & s == a;
    }

    //-RAC@ requires !x.connected;
    public static void getSetIfModifiedSince(URLConnection x, long a, long b) throws java.io.IOException {
        long p = x.getIfModifiedSince();
        x.setIfModifiedSince(a);
        long q = x.getIfModifiedSince();
        x.setIfModifiedSince(b);
        long r = x.getIfModifiedSince();
        x.setIfModifiedSince(q);
        long s = x.getIfModifiedSince();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetDefaultUseCaches(URLConnection x, boolean a, boolean b) throws java.io.IOException {
        boolean p = x.getDefaultUseCaches();
        x.setDefaultUseCaches(a);
        boolean q = x.getDefaultUseCaches();
        x.setDefaultUseCaches(b);
        boolean r = x.getDefaultUseCaches();
        x.setDefaultUseCaches(q);
        boolean s = x.getDefaultUseCaches();
        //@ check q == a & r == b & s == a;
    }

    public static void badTimeout(URLConnection c, int n) throws java.io.IOException {
        if (n >= 0) return;
        boolean t0 = false;
        try { c.setConnectTimeout(n); } catch (IllegalArgumentException e) { t0 = true; }
        boolean t1 = false;
        try { c.setReadTimeout(n); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t0 & t1;
    }

    public static void setWhenConnected(URLConnection c, boolean b) throws java.io.IOException {
        //-RAC@ assume c.connected;
        boolean t0 = false;
        try { c.setDoInput(b); } catch (IllegalStateException e) { t0 = true; }
        boolean t1 = false;
        try { c.setDoOutput(b); } catch (IllegalStateException e) { t1 = true; }
        boolean t2 = false;
        try { c.setAllowUserInteraction(b); } catch (IllegalStateException e) { t2 = true; }
        boolean t3 = false;
        try { c.setUseCaches(b); } catch (IllegalStateException e) { t3 = true; }
        boolean t4 = false;
        try { c.setIfModifiedSince(5); } catch (IllegalStateException e) { t4 = true; }
        //@ check t0 & t1 & t2 & t3 & t4;
    }

    public static void propertiesWhenConnected(URLConnection c, String s) throws java.io.IOException {
        //-RAC@ assume c.connected;
        boolean t0 = false;
        try { c.setRequestProperty(s, s); } catch (IllegalStateException e) { t0 = true; }
        boolean t1 = false;
        try { c.addRequestProperty(s, s); } catch (IllegalStateException e) { t1 = true; }
        boolean t2 = false;
        try { String p = c.getRequestProperty(s); } catch (IllegalStateException e) { t2 = true; }
        boolean t3 = false;
        try { java.util.Map<String, java.util.List<String>> m = c.getRequestProperties(); } catch (IllegalStateException e) { t3 = true; }
        //@ check t0 & t1 & t2 & t3;
    }
}
