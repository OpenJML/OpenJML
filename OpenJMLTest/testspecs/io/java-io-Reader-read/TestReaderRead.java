import java.io.IOException;
import java.io.Reader;
import java.io.StringReader;

// Tests the bounds of Reader.read(char[],int,int) on an open reader (#1358).
// Each wrong_ method makes one false claim, which must be reported.
public class TestReaderRead {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        read();
        readNothing();
        badOffset();
        badLength();
        wrong_negativeOffset();
        wrong_negativeLength();
        wrong_tooLong();
        System.out.println("DONE");
    }

    public static void read() throws IOException {
        Reader r = new StringReader("abc");
        r.read(new char[4], 1, 3);
    }

    public static void readNothing() throws IOException {
        Reader r = new StringReader("abc");
        r.read(new char[4], 4, 0);
    }

    public static void badOffset() throws IOException {
        try {
            Reader r = new StringReader("abc");
            r.read(new char[2], 5, 1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void badLength() throws IOException {
        try {
            Reader r = new StringReader("abc");
            r.read(new char[2], 1, 2);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void wrong_negativeOffset() throws IOException {
        boolean threw = false;
        try {
            Reader r = new StringReader("abc");
            r.read(new char[2], -1, 1);
        } catch (IndexOutOfBoundsException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_negativeLength() throws IOException {
        boolean threw = false;
        try {
            Reader r = new StringReader("abc");
            r.read(new char[2], 0, -1);
        } catch (IndexOutOfBoundsException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_tooLong() throws IOException {
        boolean threw = false;
        try {
            Reader r = new StringReader("abc");
            r.read(new char[2], 1, 2);
        } catch (IndexOutOfBoundsException e) {
            threw = true;
        }
        //@ check !threw;
    }
}
