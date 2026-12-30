import java.nio.charset.*;

public class TestCodingErrorAction {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants();
        wrong_constants_1();
        wrong_constants_2();
        wrong_constants_3();
        text();
        wrong_text_1();
        wrong_text_2();
        wrong_text_3();
        System.out.println("DONE");
    }

    public static void constants() {
        //@ check CodingErrorAction.IGNORE != CodingErrorAction.REPLACE;
        //@ check CodingErrorAction.IGNORE != CodingErrorAction.REPORT;
        //@ check CodingErrorAction.REPLACE != CodingErrorAction.REPORT;
    }

    public static void text() {
        String s = CodingErrorAction.IGNORE.toString();
        //@ check s.equals("IGNORE");
        String t = CodingErrorAction.REPLACE.toString();
        //@ check t.equals("REPLACE");
        String u = CodingErrorAction.REPORT.toString();
        //@ check u.equals("REPORT");
    }

    public static void wrong_constants_1() {
        //@ check CodingErrorAction.IGNORE == CodingErrorAction.REPLACE;
    }

    public static void wrong_constants_2() {
        //@ check CodingErrorAction.IGNORE == CodingErrorAction.REPORT;
    }

    public static void wrong_constants_3() {
        //@ check CodingErrorAction.REPLACE == CodingErrorAction.REPORT;
    }

    public static void wrong_text_1() {
        String s = CodingErrorAction.IGNORE.toString();
        //@ check !(s.equals("IGNORE"));
    }

    public static void wrong_text_2() {
        String s = CodingErrorAction.IGNORE.toString();
        String t = CodingErrorAction.REPLACE.toString();
        //@ check !(t.equals("REPLACE"));
    }

    public static void wrong_text_3() {
        String s = CodingErrorAction.IGNORE.toString();
        String t = CodingErrorAction.REPLACE.toString();
        String u = CodingErrorAction.REPORT.toString();
        //@ check !(u.equals("REPORT"));
    }
}
