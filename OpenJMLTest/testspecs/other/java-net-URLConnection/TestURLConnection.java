import java.net.*;

public class TestURLConnection {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        timeouts(new URL("http://a.b/c").openConnection());
        wrong_timeouts_1(new URL("http://a.b/c").openConnection());
        wrong_timeouts_2(new URL("http://a.b/c").openConnection());
        badTimeout(new URL("http://a.b/c").openConnection());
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
        System.out.println("DONE");
    }

    public static void timeouts(URLConnection c) throws java.io.IOException {
        c.setConnectTimeout(5);
        c.setReadTimeout(7);
        //@ check c.getConnectTimeout() == 5;
        //@ check c.getReadTimeout() == 7;
    }

    public static void badTimeout(URLConnection c) throws java.io.IOException {
        boolean thrown = false;
        try { c.setReadTimeout(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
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
}
