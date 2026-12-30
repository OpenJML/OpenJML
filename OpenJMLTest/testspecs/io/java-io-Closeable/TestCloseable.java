import java.io.*;

public class TestCloseable {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        closeTwice(new StringReader("a"));
        System.out.println("DONE");
    }

    public static void closeTwice(Closeable c) throws IOException {
        c.close();
        //-RAC@ check !c.isOpen;
        c.close();
        //-RAC@ check !c.isOpen;
    }
}
