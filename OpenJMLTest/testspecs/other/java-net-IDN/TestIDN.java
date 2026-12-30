import java.net.*;

public class TestIDN {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        convert("a.b");
        wrong_convert_1("a.b");
        wrong_convert_2("a.b");
        flags("a.b");
        wrong_flags("a.b");
        System.out.println("DONE");
    }

    public static void convert(String s) {
        String t = IDN.toUnicode(s), u = IDN.toUnicode(s, IDN.ALLOW_UNASSIGNED);
        //@ check t != null & u != null;
        try { t = IDN.toASCII(s); } catch (IllegalArgumentException e) { }
        //@ check t != null;
    }

    public static void wrong_convert_1(String s) {
        String t = IDN.toUnicode(s), u = IDN.toUnicode(s, IDN.ALLOW_UNASSIGNED);
        //@ check !(t != null & u != null);
    }

    public static void wrong_convert_2(String s) {
        String t = IDN.toUnicode(s), u = IDN.toUnicode(s, IDN.ALLOW_UNASSIGNED);
        try { t = IDN.toASCII(s); } catch (IllegalArgumentException e) { }
        //@ check t == null;
    }

    public static void flags(String s) {
        String t = IDN.toASCII(s, IDN.ALLOW_UNASSIGNED);
        //@ check t != null;
    }

    public static void wrong_flags(String s) {
        String t = IDN.toASCII(s, IDN.ALLOW_UNASSIGNED);
        //@ check t == null;
    }
}
