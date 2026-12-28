// Conversion of strings to long (#1353)
@org.jmlspecs.annotation.NullableByDefault
public class TestLongParse {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        parse();
        wrong_parse();
        wrong_parseBad();
        System.out.println("DONE");
    }

    public static void parse() {
        long a = Long.parseLong("12");
        long b = Long.parseLong("12", 10);
        //@ check a == b;
    }

    public static void wrong_parse() {
        long a = Long.parseLong("12");
        long b = Long.parseLong("12", 10);
        //@ check a != b;
    }

    public static void wrong_parseBad() {
        boolean threw = false;
        try {
            Long.parseLong("abc");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check !threw;
    }
}
