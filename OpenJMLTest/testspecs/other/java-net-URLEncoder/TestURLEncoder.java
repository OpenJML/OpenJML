import java.net.*;

public class TestURLEncoder {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.UnsupportedEncodingException {
        empty();
        wrong_empty_1();
        wrong_empty_2();
        text("a+b");
        wrong_text_1("a+b");
        wrong_text_2("a+b");
        oldEncode();
        wrong_oldEncode("a b");
        System.out.println("DONE");
    }

    public static void empty() throws java.io.UnsupportedEncodingException {
        String s = URLEncoder.encode("", java.nio.charset.StandardCharsets.UTF_8);
        //@ check s.length() == 0;
        String t = URLEncoder.encode("", "UTF-8");
        //@ check t.length() == 0;
    }

    public static void text(String x) throws java.io.UnsupportedEncodingException {
        String s = URLEncoder.encode(x, java.nio.charset.StandardCharsets.UTF_8);
        //@ check s != null;
        String t = URLEncoder.encode(x, "UTF-8");
        //@ check t != null;
    }

    public static void wrong_empty_1() throws java.io.UnsupportedEncodingException {
        String s = URLEncoder.encode("", java.nio.charset.StandardCharsets.UTF_8);
        //@ check s.length() != 0;
    }

    public static void wrong_empty_2() throws java.io.UnsupportedEncodingException {
        String s = URLEncoder.encode("", java.nio.charset.StandardCharsets.UTF_8);
        String t = URLEncoder.encode("", "UTF-8");
        //@ check t.length() != 0;
    }

    public static void wrong_text_1(String x) throws java.io.UnsupportedEncodingException {
        String s = URLEncoder.encode(x, java.nio.charset.StandardCharsets.UTF_8);
        //@ check s == null;
    }

    public static void wrong_text_2(String x) throws java.io.UnsupportedEncodingException {
        String s = URLEncoder.encode(x, java.nio.charset.StandardCharsets.UTF_8);
        String t = URLEncoder.encode(x, "UTF-8");
        //@ check t == null;
    }

    public static void oldEncode() throws java.io.UnsupportedEncodingException {
        String s = URLEncoder.encode(""), u = URLEncoder.encode("a b");
        //@ check s.length() == 0 & u != null;
    }

    public static void wrong_oldEncode(String t) throws java.io.UnsupportedEncodingException {
        String u = URLEncoder.encode(t);
        //@ check u.length() == 0;
    }
}
