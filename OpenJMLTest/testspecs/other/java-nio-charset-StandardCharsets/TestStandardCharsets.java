import java.nio.charset.*;

public class TestStandardCharsets {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants();
        wrong_distinct();
        System.out.println("DONE");
    }

    public static void constants() {
        Charset a = StandardCharsets.UTF_8, b = StandardCharsets.US_ASCII, c = StandardCharsets.ISO_8859_1;
        Charset d = StandardCharsets.UTF_16, e = StandardCharsets.UTF_16BE, f = StandardCharsets.UTF_16LE;
        //@ check a != null & b != null & c != null & d != null & e != null & f != null;
    }

    public static void wrong_distinct() {
        //@ check StandardCharsets.UTF_8 == StandardCharsets.US_ASCII;
    }
}
