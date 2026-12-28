import java.io.ByteArrayInputStream;
import java.util.NoSuchElementException;
import java.util.Scanner;

// Tests Scanner.nextFloat (#1358).
// Each wrong_ method makes one false claim, which must be reported.
public class TestScanner {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        nextFloat();
        wrong_nextFloatNoInput();
        wrong_nextFloatNotANumber();
        System.out.println("DONE");
    }

    public static void nextFloat() {
        Scanner s = new Scanner(new ByteArrayInputStream(new byte[] { '5' }));
        try {
            float f = s.nextFloat();
        } catch (NoSuchElementException | IllegalStateException e) {
        }
    }

    public static void wrong_nextFloatNoInput() {
        boolean threw = false;
        try {
            new Scanner(new ByteArrayInputStream(new byte[] {})).nextFloat();
        } catch (NoSuchElementException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_nextFloatNotANumber() {
        boolean threw = false;
        try {
            new Scanner(new ByteArrayInputStream(new byte[] { 'x' })).nextFloat();
        } catch (NoSuchElementException e) {
            threw = true;
        }
        //@ check !threw;
    }
}
