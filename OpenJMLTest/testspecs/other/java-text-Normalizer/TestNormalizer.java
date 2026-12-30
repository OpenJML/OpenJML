import java.text.*;

public class TestNormalizer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        wrong_empty_1();
        wrong_empty_2();
        text("abc");
        wrong_text("abc");
        forms();
        wrong_forms_1();
        wrong_forms_2();
        System.out.println("DONE");
    }

    public static void empty() {
        String s = Normalizer.normalize("", Normalizer.Form.NFC);
        //@ check s.length() == 0;
        boolean b = Normalizer.isNormalized("", Normalizer.Form.NFD);
        //@ check b;
    }

    public static void text(String x) {
        String s = Normalizer.normalize(x, Normalizer.Form.NFKC);
        //@ check s != null;
    }

    public static void wrong_empty_1() {
        String s = Normalizer.normalize("", Normalizer.Form.NFC);
        //@ check s.length() != 0;
    }

    public static void wrong_empty_2() {
        String s = Normalizer.normalize("", Normalizer.Form.NFC);
        boolean b = Normalizer.isNormalized("", Normalizer.Form.NFD);
        //@ check !b;
    }

    public static void wrong_text(String x) {
        String s = Normalizer.normalize(x, Normalizer.Form.NFKC);
        //@ check s == null;
    }

    public static void forms() {
        Normalizer.Form[] f = Normalizer.Form.values();
        //@ check f.length == 4;
        Normalizer.Form g = Normalizer.Form.valueOf("NFC");
        //@ check g != null;
    }

    public static void wrong_forms_1() {
        Normalizer.Form[] f = Normalizer.Form.values();
        //@ check f.length != 4;
    }

    public static void wrong_forms_2() {
        Normalizer.Form[] f = Normalizer.Form.values();
        Normalizer.Form g = Normalizer.Form.valueOf("NFC");
        //@ check g == null;
    }
}
