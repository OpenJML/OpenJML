import java.net.*;

public class TestAuthenticator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        setDefault();
        wrong_setDefault_1();
        wrong_setDefault_2();
        request();
        requestForHost("a.b");
        wrong_requestForHost("a.b");
        requestForUrl(new URL("http://a.b/c"));
        wrong_requestForUrl(new URL("http://a.b/c"));
        requestOf(new URL("http://a.b/c"), new Full());
        wrong_requestOf(new URL("http://a.b/c"), new Full());
        requestInstance(new Full());
        wrong_requestInstance(new Full());
        query(new Full());
        wrong_query(new Full());
        types("PROXY");
        wrong_types_1("PROXY");
        wrong_types_2("PROXY");
        System.out.println("DONE");
    }

    static class Full extends Authenticator {
        public Full() { }

        public void query() {
            /*@ nullable */ InetAddress s = getRequestingSite();
            //@ check s == getRequestingSite();
            /*@ nullable */ String p = getRequestingProtocol(), q = getRequestingPrompt(), r = getRequestingScheme();
            //@ check p == getRequestingProtocol() & q == getRequestingPrompt() & r == getRequestingScheme();
            /*@ nullable */ URL u = getRequestingURL();
            //@ check u == getRequestingURL();
            /*@ nullable */ RequestorType t = getRequestorType();
            //@ check t == getRequestorType();
        }

        protected /*@ nullable */ PasswordAuthentication getPasswordAuthentication() { return super.getPasswordAuthentication(); }
    }

    static class Auth extends Authenticator {
        public void port() {
            int n = getRequestingPort(), m = getRequestingPort();
            //@ check n == m;
            /*@ nullable */ String h = getRequestingHost(), k = getRequestingHost();
            //@ check h == k;
        }
    }

    public static void setDefault() {
        Authenticator a = new Auth();
        Authenticator.setDefault(a);
        /*@ nullable */ Authenticator b = Authenticator.getDefault();
        //@ check b == a;
        Authenticator.setDefault(null);
        b = Authenticator.getDefault();
        //@ check b == null;
    }

    public static void request() {
        /*@ nullable */ PasswordAuthentication p = Authenticator.requestPasswordAuthentication(null, 80, "http", "a", "basic");
    }

    public static void wrong_setDefault_1() {
        Authenticator a = new Auth();
        Authenticator.setDefault(a);
        /*@ nullable */ Authenticator b = Authenticator.getDefault();
        //@ check b != a;
    }

    public static void wrong_setDefault_2() {
        Authenticator a = new Auth();
        Authenticator.setDefault(a);
        /*@ nullable */ Authenticator b = Authenticator.getDefault();
        Authenticator.setDefault(null);
        b = Authenticator.getDefault();
        //@ check b != null;
    }

    public static void requestForHost(String h) throws java.io.IOException {
        /*@ nullable */ PasswordAuthentication p = Authenticator.requestPasswordAuthentication(h, null, 80, "http", "a", "basic");
        //@ check h != null;
    }

    public static void requestForUrl(URL u) throws java.io.IOException {
        /*@ nullable */ PasswordAuthentication p = Authenticator.requestPasswordAuthentication("a.b", null, 80, "http", "a", "basic", u, Authenticator.RequestorType.SERVER);
        //@ check u != null;
    }

    public static void requestOf(URL u, Full a) throws java.io.IOException {
        /*@ nullable */ PasswordAuthentication p = Authenticator.requestPasswordAuthentication(a, "a.b", null, 80, "http", "a", "basic", u, Authenticator.RequestorType.SERVER);
        //@ check u != null;
    }

    public static void requestInstance(Full a) throws java.io.IOException {
        /*@ nullable */ PasswordAuthentication p = a.requestPasswordAuthenticationInstance(null, null, 80, null, null, null, null, null);
        //@ check a != null;
    }

    public static void query(Full a) throws java.io.IOException {
        a.query();
        //@ check a != null;
    }

    public static void types(String s) throws java.io.IOException {
        Authenticator.RequestorType[] a = Authenticator.RequestorType.values();
        //@ check a.length == 2;
        Authenticator.RequestorType t = Authenticator.RequestorType.valueOf(s);
        //@ check t != null;
    }

    public static void wrong_requestForHost(String h) throws java.io.IOException {
        /*@ nullable */ PasswordAuthentication p = Authenticator.requestPasswordAuthentication(h, null, 80, "http", "a", "basic");
        //@ check h == null;
    }

    public static void wrong_requestForUrl(URL u) throws java.io.IOException {
        /*@ nullable */ PasswordAuthentication p = Authenticator.requestPasswordAuthentication("a.b", null, 80, "http", "a", "basic", u, Authenticator.RequestorType.SERVER);
        //@ check u == null;
    }

    public static void wrong_requestOf(URL u, Full a) throws java.io.IOException {
        /*@ nullable */ PasswordAuthentication p = Authenticator.requestPasswordAuthentication(a, "a.b", null, 80, "http", "a", "basic", u, Authenticator.RequestorType.SERVER);
        //@ check u == null;
    }

    public static void wrong_requestInstance(Full a) throws java.io.IOException {
        /*@ nullable */ PasswordAuthentication p = a.requestPasswordAuthenticationInstance(null, null, 80, null, null, null, null, null);
        //@ check a == null;
    }

    public static void wrong_query(Full a) throws java.io.IOException {
        a.query();
        //@ check a == null;
    }

    public static void wrong_types_1(String s) throws java.io.IOException {
        Authenticator.RequestorType[] a = Authenticator.RequestorType.values();
        //@ check a.length != 2;
    }

    public static void wrong_types_2(String s) throws java.io.IOException {
        Authenticator.RequestorType[] a = Authenticator.RequestorType.values();
        Authenticator.RequestorType t = Authenticator.RequestorType.valueOf(s);
        //@ check t == null;
    }
}
