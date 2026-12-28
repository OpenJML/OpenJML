import java.net.*;

public class TestURIValues {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        string();
        schemeSpecificPart();
        create_throws();
        equality();
        compareTo_null();
        wrong_string();
        wrong_create_throws();
        wrong_equals();
        wrong_equals_sameComponents();
        wrong_compareTo();
        System.out.println("DONE");
    }

    public static void string() throws Exception {
        String s = "http://h/p";
        URI u = URI.create(s);
        String t = u.toString();
        //@ check t.equals(s);
        URI v = new URI(s);
        String w = v.toString();
        //@ check w.equals(s);
        //@ check u != v;
        String a = u.toASCIIString();
        //@ check a != null;
    }

    public static void schemeSpecificPart() throws Exception {
        URI u = URI.create("mailto:a%20b");
        String s1 = u.getSchemeSpecificPart();
        String s2 = u.getSchemeSpecificPart();
        //@ check s1.equals(s2);
        String r1 = u.getRawSchemeSpecificPart();
        String r2 = u.getRawSchemeSpecificPart();
        //@ check r1.equals(r2);
    }

    public static void create_throws() throws Exception {
        boolean threw = false;
        try { URI.create(":"); } catch (IllegalArgumentException e) { threw = true; }
        boolean threw2 = false;
        try { new URI(":"); } catch (URISyntaxException e) { threw2 = true; }
        //@ check threw == threw2;
    }

    public static void equality() throws Exception {
        URI u = URI.create("http://h/p");
        URI v = URI.create("HTTP://H/p");
        //@ check u.equals(u) & !u.equals(null) & !u.equals("http://h/p");
        //@ check u.equals(v) ==> u.hashCode() == v.hashCode() & u.getPort() == v.getPort();
        //@ check (u.compareTo(v) == 0) == u.equals(v);
        //@ check u.compareTo(u) == 0;
    }

    public static void compareTo_null() throws Exception {
        URI u = URI.create("a");
        boolean threw = false;
        try { u.compareTo(null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void wrong_string() throws Exception {
        URI u = URI.create("a");
        String s = u.toString();
        //@ check s.equals("b");
    }

    public static void wrong_create_throws() throws Exception {
        boolean threw = false;
        try { URI.create(":"); } catch (IllegalArgumentException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_equals() throws Exception {
        URI u = URI.create("http://h/p");
        URI v = URI.create("http://h/q");
        //@ check u.equals(v);
    }

    public static void wrong_equals_sameComponents() throws Exception {
        URI u = URI.create("http://h/p");
        URI v = URI.create("HTTP://H/p");
        /*@ nullable */ String h = u.getHost();
        //@ check u.equals(v) & h != null ==> h.equals(v.getHost());
    }

    public static void wrong_compareTo() throws Exception {
        URI u = URI.create("a");
        URI v = URI.create("b");
        //@ check u.compareTo(v) == 0;
    }
}
