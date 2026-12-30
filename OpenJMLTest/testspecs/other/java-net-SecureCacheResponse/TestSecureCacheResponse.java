import java.net.*;

public class TestSecureCacheResponse {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        query(new Response());
        wrong_query_1(new Response());
        wrong_query_2(new Response());
        session(new Response());
        wrong_session(new Response());
        System.out.println("DONE");
    }

    static class Response extends SecureCacheResponse {
        public Response() { }
        public java.util.Map<String, java.util.List<String>> getHeaders() { return new java.util.HashMap<>(); }
        public java.io.InputStream getBody() { return java.io.InputStream.nullInputStream(); }
        public String getCipherSuite() { return "a"; }
        public /*@ nullable */ java.util.List<java.security.cert.Certificate> getLocalCertificateChain() { return null; }
        public java.util.List<java.security.cert.Certificate> getServerCertificateChain() { return java.util.List.of(); }
        public /*@ nullable */ java.security.Principal getPeerPrincipal() { return null; }
        public /*@ nullable */ java.security.Principal getLocalPrincipal() { return null; }
    }

    public static void query(SecureCacheResponse r) throws java.io.IOException {
        String s = r.getCipherSuite();
        //@ check s != null;
        java.util.List<java.security.cert.Certificate> c = r.getServerCertificateChain();
        //@ check c != null;
        /*@ nullable */ java.util.List<java.security.cert.Certificate> l = r.getLocalCertificateChain();
        /*@ nullable */ java.security.Principal p = r.getPeerPrincipal(), q = r.getLocalPrincipal();
    }

    public static void session(SecureCacheResponse r) throws java.io.IOException {
        try {
            java.util.Optional<javax.net.ssl.SSLSession> o = r.getSSLSession();
        } catch (UnsupportedOperationException e) { }
        //@ check r != null;
    }

    public static void wrong_query_1(SecureCacheResponse r) throws java.io.IOException {
        String s = r.getCipherSuite();
        //@ check s == null;
    }

    public static void wrong_query_2(SecureCacheResponse r) throws java.io.IOException {
        String s = r.getCipherSuite();
        java.util.List<java.security.cert.Certificate> c = r.getServerCertificateChain();
        //@ check c == null;
    }

    public static void wrong_session(SecureCacheResponse r) throws java.io.IOException {
        try {
            java.util.Optional<javax.net.ssl.SSLSession> o = r.getSSLSession();
        } catch (UnsupportedOperationException e) { }
        //@ check r == null;
    }
}
