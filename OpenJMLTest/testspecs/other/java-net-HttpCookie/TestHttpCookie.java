import java.net.*;

public class TestHttpCookie {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        wrong_construct_4();
        wrong_construct_5();
        wrong_construct_6();
        wrong_construct_7();
        wrong_construct_8();
        wrong_construct_9();
        wrong_construct_10();
        wrong_construct_11();
        wrong_construct_12();
        setters(new HttpCookie("n", "v"), "s", true, 7L);
        wrong_setters_1(new HttpCookie("n", "v"), "s", true, 7L);
        wrong_setters_2(new HttpCookie("n", "v"), "s", true, 7L);
        wrong_setters_3(new HttpCookie("n", "v"), "s", true, 7L);
        wrong_setters_4(new HttpCookie("n", "v"), "s", true, 7L);
        wrong_setters_5(new HttpCookie("n", "v"), "s", true, 7L);
        wrong_setters_6(new HttpCookie("n", "v"), "s", true, 7L);
        wrong_setters_7(new HttpCookie("n", "v"), "s", true, 7L);
        wrong_setters_8(new HttpCookie("n", "v"), "s", true, 7L);
        wrong_setters_9(new HttpCookie("n", "v"), "s", true, 7L);
        wrong_setters_10(new HttpCookie("n", "v"), "s", true, 7L);
        domain(new HttpCookie("n", "v"));
        wrong_domain_1(new HttpCookie("n", "v"));
        wrong_domain_2(new HttpCookie("n", "v"));
        nulls(new HttpCookie("n", "v"));
        wrong_nulls_1(new HttpCookie("n", "v"));
        wrong_nulls_2(new HttpCookie("n", "v"));
        expired(new HttpCookie("n", "v"));
        wrong_expired_1(new HttpCookie("n", "v"));
        wrong_expired_2(new HttpCookie("n", "v"));
        badVersion(new HttpCookie("n", "v"));
        wrong_badVersion(new HttpCookie("n", "v"));
        matches();
        wrong_matches_1();
        wrong_matches_2();
        equality(new HttpCookie("n", "v"));
        wrong_equality_1(new HttpCookie("n", "v"));
        wrong_equality_2(new HttpCookie("n", "v"));
        wrong_equality_3(new HttpCookie("n", "v"));
        wrong_equality_4(new HttpCookie("n", "v"));
        wrong_equality_5(new HttpCookie("n", "v"));
        parse();
        wrong_parse();
        getSetValue(new HttpCookie("a", "b"), "c", "d");
        getSetComment(new HttpCookie("a", "b"), "c", "d");
        getSetCommentURL(new HttpCookie("a", "b"), "c", "d");
        getSetPortlist(new HttpCookie("a", "b"), "1", "2");
        getSetPath(new HttpCookie("a", "b"), "/c", "/d");
        getSetDiscard(new HttpCookie("a", "b"), true, false);
        getSetSecure(new HttpCookie("a", "b"), true, false);
        getSetHttpOnly(new HttpCookie("a", "b"), true, false);
        getSetMaxAge(new HttpCookie("a", "b"), 1, 2);
        getSetVersion(new HttpCookie("a", "b"), 1, 0);
        sameHash(new HttpCookie("a", "b"));
        System.out.println("DONE");
    }

    public static void construct() {
        HttpCookie c = new HttpCookie("n", "v");
        //@ check c.getName() == "n";
        //@ check c.getValue() == "v";
        //@ check c.getComment() == null;
        //@ check c.getCommentURL() == null;
        //@ check c.getDomain() == null;
        //@ check c.getPath() == null;
        //@ check c.getPortlist() == null;
        //@ check !c.getDiscard();
        //@ check !c.getSecure();
        //@ check !c.isHttpOnly();
        //@ check c.getMaxAge() == -1;
        //@ check c.getVersion() == 1;
    }

    public static void setters(HttpCookie c, String s, boolean b, long n) {
        c.setComment(s);
        //@ check c.getComment() == s;
        c.setCommentURL(s);
        //@ check c.getCommentURL() == s;
        c.setPath(s);
        //@ check c.getPath() == s;
        c.setPortlist(s);
        //@ check c.getPortlist() == s;
        c.setValue(s);
        //@ check c.getValue() == s;
        c.setDiscard(b);
        //@ check c.getDiscard() == b;
        c.setSecure(b);
        //@ check c.getSecure() == b;
        c.setHttpOnly(b);
        //@ check c.isHttpOnly() == b;
        c.setMaxAge(n);
        //@ check c.getMaxAge() == n;
        c.setVersion(0);
        //@ check c.getVersion() == 0;
    }

    public static void domain(HttpCookie c) {
        c.setDomain("D");
        //@ check c.getDomain() != null;
        c.setDomain(null);
        //@ check c.getDomain() == null;
    }

    public static void nulls(HttpCookie c) {
        c.setValue(null);
        //@ check c.getValue() == null;
        c.setPath(null);
        //@ check c.getPath() == null;
    }

    public static void expired(HttpCookie c) {
        c.setMaxAge(0);
        boolean b = c.hasExpired();
        //@ check b;
        c.setMaxAge(-5);
        boolean d = c.hasExpired();
        //@ check !d;
    }

    public static void badVersion(HttpCookie c) {
        boolean thrown = false;
        try { c.setVersion(2); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void matches() {
        boolean b = HttpCookie.domainMatches(null, "h");
        //@ check !b;
        boolean c = HttpCookie.domainMatches("d", null);
        //@ check !c;
    }

    public static void equality(HttpCookie c) {
        boolean b = c.equals(null);
        //@ check !b;
        boolean d = c.equals(c);
        //@ check d;
        Object k = c.clone();
        //@ check k != c;
        //@ check k instanceof HttpCookie;
        String s = c.toString();
        //@ check s != null;
    }

    public static void parse() {
        java.util.List<HttpCookie> l = HttpCookie.parse("Set-Cookie: a=b");
        //@ check l != null;
    }

    public static void wrong_construct_1() {
        HttpCookie c = new HttpCookie("n", "v");
        //@ check c.getName() != "n";
    }

    public static void wrong_construct_2() {
        HttpCookie c = new HttpCookie("n", "v");
        //@ check c.getValue() != "v";
    }

    public static void wrong_construct_3() {
        HttpCookie c = new HttpCookie("n", "v");
        //@ check c.getComment() != null;
    }

    public static void wrong_construct_4() {
        HttpCookie c = new HttpCookie("n", "v");
        //@ check c.getCommentURL() != null;
    }

    public static void wrong_construct_5() {
        HttpCookie c = new HttpCookie("n", "v");
        //@ check c.getDomain() != null;
    }

    public static void wrong_construct_6() {
        HttpCookie c = new HttpCookie("n", "v");
        //@ check c.getPath() != null;
    }

    public static void wrong_construct_7() {
        HttpCookie c = new HttpCookie("n", "v");
        //@ check c.getPortlist() != null;
    }

    public static void wrong_construct_8() {
        HttpCookie c = new HttpCookie("n", "v");
        //@ check c.getDiscard();
    }

    public static void wrong_construct_9() {
        HttpCookie c = new HttpCookie("n", "v");
        //@ check c.getSecure();
    }

    public static void wrong_construct_10() {
        HttpCookie c = new HttpCookie("n", "v");
        //@ check c.isHttpOnly();
    }

    public static void wrong_construct_11() {
        HttpCookie c = new HttpCookie("n", "v");
        //@ check c.getMaxAge() != -1;
    }

    public static void wrong_construct_12() {
        HttpCookie c = new HttpCookie("n", "v");
        //@ check c.getVersion() != 1;
    }

    public static void wrong_setters_1(HttpCookie c, String s, boolean b, long n) {
        c.setComment(s);
        //@ check c.getComment() != s;
    }

    public static void wrong_setters_2(HttpCookie c, String s, boolean b, long n) {
        c.setComment(s);
        c.setCommentURL(s);
        //@ check c.getCommentURL() != s;
    }

    public static void wrong_setters_3(HttpCookie c, String s, boolean b, long n) {
        c.setComment(s);
        c.setCommentURL(s);
        c.setPath(s);
        //@ check c.getPath() != s;
    }

    public static void wrong_setters_4(HttpCookie c, String s, boolean b, long n) {
        c.setComment(s);
        c.setCommentURL(s);
        c.setPath(s);
        c.setPortlist(s);
        //@ check c.getPortlist() != s;
    }

    public static void wrong_setters_5(HttpCookie c, String s, boolean b, long n) {
        c.setComment(s);
        c.setCommentURL(s);
        c.setPath(s);
        c.setPortlist(s);
        c.setValue(s);
        //@ check c.getValue() != s;
    }

    public static void wrong_setters_6(HttpCookie c, String s, boolean b, long n) {
        c.setComment(s);
        c.setCommentURL(s);
        c.setPath(s);
        c.setPortlist(s);
        c.setValue(s);
        c.setDiscard(b);
        //@ check c.getDiscard() != b;
    }

    public static void wrong_setters_7(HttpCookie c, String s, boolean b, long n) {
        c.setComment(s);
        c.setCommentURL(s);
        c.setPath(s);
        c.setPortlist(s);
        c.setValue(s);
        c.setDiscard(b);
        c.setSecure(b);
        //@ check c.getSecure() != b;
    }

    public static void wrong_setters_8(HttpCookie c, String s, boolean b, long n) {
        c.setComment(s);
        c.setCommentURL(s);
        c.setPath(s);
        c.setPortlist(s);
        c.setValue(s);
        c.setDiscard(b);
        c.setSecure(b);
        c.setHttpOnly(b);
        //@ check c.isHttpOnly() != b;
    }

    public static void wrong_setters_9(HttpCookie c, String s, boolean b, long n) {
        c.setComment(s);
        c.setCommentURL(s);
        c.setPath(s);
        c.setPortlist(s);
        c.setValue(s);
        c.setDiscard(b);
        c.setSecure(b);
        c.setHttpOnly(b);
        c.setMaxAge(n);
        //@ check c.getMaxAge() != n;
    }

    public static void wrong_setters_10(HttpCookie c, String s, boolean b, long n) {
        c.setComment(s);
        c.setCommentURL(s);
        c.setPath(s);
        c.setPortlist(s);
        c.setValue(s);
        c.setDiscard(b);
        c.setSecure(b);
        c.setHttpOnly(b);
        c.setMaxAge(n);
        c.setVersion(0);
        //@ check c.getVersion() != 0;
    }

    public static void wrong_domain_1(HttpCookie c) {
        c.setDomain("D");
        //@ check c.getDomain() == null;
    }

    public static void wrong_domain_2(HttpCookie c) {
        c.setDomain("D");
        c.setDomain(null);
        //@ check c.getDomain() != null;
    }

    public static void wrong_nulls_1(HttpCookie c) {
        c.setValue(null);
        //@ check c.getValue() != null;
    }

    public static void wrong_nulls_2(HttpCookie c) {
        c.setValue(null);
        c.setPath(null);
        //@ check c.getPath() != null;
    }

    public static void wrong_expired_1(HttpCookie c) {
        c.setMaxAge(0);
        boolean b = c.hasExpired();
        //@ check !b;
    }

    public static void wrong_expired_2(HttpCookie c) {
        c.setMaxAge(0);
        boolean b = c.hasExpired();
        c.setMaxAge(-5);
        boolean d = c.hasExpired();
        //@ check d;
    }

    public static void wrong_badVersion(HttpCookie c) {
        boolean thrown = false;
        try { c.setVersion(2); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_matches_1() {
        boolean b = HttpCookie.domainMatches(null, "h");
        //@ check b;
    }

    public static void wrong_matches_2() {
        boolean b = HttpCookie.domainMatches(null, "h");
        boolean c = HttpCookie.domainMatches("d", null);
        //@ check c;
    }

    public static void wrong_equality_1(HttpCookie c) {
        boolean b = c.equals(null);
        //@ check b;
    }

    public static void wrong_equality_2(HttpCookie c) {
        boolean b = c.equals(null);
        boolean d = c.equals(c);
        //@ check !d;
    }

    public static void wrong_equality_3(HttpCookie c) {
        boolean b = c.equals(null);
        boolean d = c.equals(c);
        Object k = c.clone();
        //@ check k == c;
    }

    public static void wrong_equality_4(HttpCookie c) {
        boolean b = c.equals(null);
        boolean d = c.equals(c);
        Object k = c.clone();
        //@ check !(k instanceof HttpCookie);
    }

    public static void wrong_equality_5(HttpCookie c) {
        boolean b = c.equals(null);
        boolean d = c.equals(c);
        Object k = c.clone();
        String s = c.toString();
        //@ check s == null;
    }

    public static void wrong_parse() {
        java.util.List<HttpCookie> l = HttpCookie.parse("Set-Cookie: a=b");
        //@ check l == null;
    }

    public static void getSetValue(HttpCookie x, String a, String b) {
        /*@ nullable */ String p = x.getValue();
        x.setValue(a);
        /*@ nullable */ String q = x.getValue();
        x.setValue(b);
        /*@ nullable */ String r = x.getValue();
        x.setValue(q);
        /*@ nullable */ String s = x.getValue();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetComment(HttpCookie x, String a, String b) {
        /*@ nullable */ String p = x.getComment();
        x.setComment(a);
        /*@ nullable */ String q = x.getComment();
        x.setComment(b);
        /*@ nullable */ String r = x.getComment();
        x.setComment(q);
        /*@ nullable */ String s = x.getComment();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetCommentURL(HttpCookie x, String a, String b) {
        /*@ nullable */ String p = x.getCommentURL();
        x.setCommentURL(a);
        /*@ nullable */ String q = x.getCommentURL();
        x.setCommentURL(b);
        /*@ nullable */ String r = x.getCommentURL();
        x.setCommentURL(q);
        /*@ nullable */ String s = x.getCommentURL();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetPortlist(HttpCookie x, String a, String b) {
        /*@ nullable */ String p = x.getPortlist();
        x.setPortlist(a);
        /*@ nullable */ String q = x.getPortlist();
        x.setPortlist(b);
        /*@ nullable */ String r = x.getPortlist();
        x.setPortlist(q);
        /*@ nullable */ String s = x.getPortlist();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetPath(HttpCookie x, String a, String b) {
        /*@ nullable */ String p = x.getPath();
        x.setPath(a);
        /*@ nullable */ String q = x.getPath();
        x.setPath(b);
        /*@ nullable */ String r = x.getPath();
        x.setPath(q);
        /*@ nullable */ String s = x.getPath();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetDiscard(HttpCookie x, boolean a, boolean b) {
        boolean p = x.getDiscard();
        x.setDiscard(a);
        boolean q = x.getDiscard();
        x.setDiscard(b);
        boolean r = x.getDiscard();
        x.setDiscard(q);
        boolean s = x.getDiscard();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetSecure(HttpCookie x, boolean a, boolean b) {
        boolean p = x.getSecure();
        x.setSecure(a);
        boolean q = x.getSecure();
        x.setSecure(b);
        boolean r = x.getSecure();
        x.setSecure(q);
        boolean s = x.getSecure();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetHttpOnly(HttpCookie x, boolean a, boolean b) {
        boolean p = x.isHttpOnly();
        x.setHttpOnly(a);
        boolean q = x.isHttpOnly();
        x.setHttpOnly(b);
        boolean r = x.isHttpOnly();
        x.setHttpOnly(q);
        boolean s = x.isHttpOnly();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetMaxAge(HttpCookie x, long a, long b) {
        long p = x.getMaxAge();
        x.setMaxAge(a);
        long q = x.getMaxAge();
        x.setMaxAge(b);
        long r = x.getMaxAge();
        x.setMaxAge(q);
        long s = x.getMaxAge();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetVersion(HttpCookie x, int a, int b) {
        if (a < 0 || b < 0 || a > 1 || b > 1) return;
        int p = x.getVersion();
        x.setVersion(a);
        int q = x.getVersion();
        x.setVersion(b);
        int r = x.getVersion();
        x.setVersion(q);
        int s = x.getVersion();
        //@ check q == a & r == b & s == a;
    }

    public static void sameHash(HttpCookie x) {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }
}
