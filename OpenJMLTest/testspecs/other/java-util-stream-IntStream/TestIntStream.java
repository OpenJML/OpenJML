import java.util.stream.IntStream;

/** Tests of IntStream.range and rangeClosed (#1360); other methods are not yet covered.
    The claims about the model field values are not for RAC, as in the specs.
    Each wrong_ method has one claim that is false. */
public class TestIntStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        rangeEmpty();
        wrong_rangeEmpty();
        rangeClosedEmpty();
        wrong_rangeClosedEmpty();
        range();
        wrong_range();
        rangeClosed();
        wrong_rangeClosed();
        rangeSame();
        System.out.println("END");
    }

    public static void rangeEmpty() {
        IntStream s = IntStream.range(5, 3);
        //-RAC@ check s.values.length == 0;
    }

    public static void wrong_rangeEmpty() {
        IntStream s = IntStream.range(5, 3);
        //-RAC@ check s.values.length != 0;
    }

    public static void rangeClosedEmpty() {
        IntStream s = IntStream.rangeClosed(5, 3);
        //-RAC@ check s.values.length == 0;
    }

    public static void wrong_rangeClosedEmpty() {
        IntStream s = IntStream.rangeClosed(5, 3);
        //-RAC@ check s.values.length != 0;
    }

    public static void range() {
        IntStream s = IntStream.range(3, 5);
        //-RAC@ check s.values.length == 2;
    }

    public static void wrong_range() {
        IntStream s = IntStream.range(3, 5);
        //-RAC@ check s.values.length == 3;
    }

    public static void rangeClosed() {
        IntStream s = IntStream.rangeClosed(3, 5);
        //-RAC@ check s.values.length == 3;
    }

    public static void wrong_rangeClosed() {
        IntStream s = IntStream.rangeClosed(3, 5);
        //-RAC@ check s.values.length == 2;
    }

    public static void rangeSame() {
        IntStream s = IntStream.range(3, 3);
        //-RAC@ check s.values.length == 0;
    }
}
