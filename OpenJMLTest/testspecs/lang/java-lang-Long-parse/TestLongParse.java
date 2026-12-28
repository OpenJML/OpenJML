// Conversion of strings to long (#1353). ESC only, so main does not call these methods:
// RAC reports the expected NumberFormatException as unexpected
@org.jmlspecs.annotation.NullableByDefault
public class TestLongParse {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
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
