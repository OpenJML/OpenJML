import java.net.*;

public class TestURLDecoder {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.UnsupportedEncodingException {
        empty();
        wrong_empty_1();
        wrong_empty_2();
        text("a+b");
        wrong_text_1("a+b");
        wrong_text_2("a+b");
        oldDecode("a+b");
        wrong_oldDecode("a+b");
        System.out.println("DONE");
    }

    public static void empty() throws java.io.UnsupportedEncodingException {
        String s = URLDecoder.decode("", java.nio.charset.StandardCharsets.UTF_8);
        //@ check s.length() == 0;
        String t = URLDecoder.decode("", "UTF-8");
        //@ check t.length() == 0;
    }

    public static void text(String x) throws java.io.UnsupportedEncodingException {
        String s = URLDecoder.decode(x, java.nio.charset.StandardCharsets.UTF_8);
        //@ check s != null;
        String t = URLDecoder.decode(x, "UTF-8");
        //@ check t != null;
    }

    public static void wrong_empty_1() throws java.io.UnsupportedEncodingException {
        String s = URLDecoder.decode("", java.nio.charset.StandardCharsets.UTF_8);
        //@ check s.length() != 0;
    }

    public static void wrong_empty_2() throws java.io.UnsupportedEncodingException {
        String s = URLDecoder.decode("", java.nio.charset.StandardCharsets.UTF_8);
        String t = URLDecoder.decode("", "UTF-8");
        //@ check t.length() != 0;
    }

    public static void wrong_text_1(String x) throws java.io.UnsupportedEncodingException {
        String s = URLDecoder.decode(x, java.nio.charset.StandardCharsets.UTF_8);
        //@ check s == null;
    }

    public static void wrong_text_2(String x) throws java.io.UnsupportedEncodingException {
        String s = URLDecoder.decode(x, java.nio.charset.StandardCharsets.UTF_8);
        String t = URLDecoder.decode(x, "UTF-8");
        //@ check t == null;
    }

    public static void oldDecode(String t) throws java.io.UnsupportedEncodingException {
        String s = URLDecoder.decode(""), u = URLDecoder.decode("a");
        //@ check s.length() == 0 & u != null;
    }

    public static void wrong_oldDecode(String t) throws java.io.UnsupportedEncodingException {
        String u = URLDecoder.decode(t);
        //@ check u.length() == 0;
    }
}
