import java.io.*;

public class TestPipedInputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        connect(new PipedOutputStream());
        wrong_connect_1(new PipedOutputStream());
        wrong_connect_2(new PipedOutputStream());
        connectLater(new PipedInputStream(), new PipedOutputStream());
        wrong_connectLater(new PipedInputStream(), new PipedOutputStream());
        badSize();
        wrong_badSize();
        System.out.println("DONE");
    }

    public static void connect(PipedOutputStream b) throws IOException {
        PipedInputStream a = new PipedInputStream(b);
        //-RAC@ check a.isOpen;
        a.close();
        //-RAC@ check !a.isOpen;
    }

    public static void connectLater(PipedInputStream a, PipedOutputStream b) throws IOException {
        //-RAC@ assume a.isOpen;
        a.connect(b);
        //-RAC@ check a.isOpen;
    }

    public static void badSize() throws IOException {
        boolean thrown = false;
        try { new PipedInputStream(0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_connect_1(PipedOutputStream b) throws IOException {
        PipedInputStream a = new PipedInputStream(b);
        //-RAC@ check !a.isOpen;
    }

    public static void wrong_connect_2(PipedOutputStream b) throws IOException {
        PipedInputStream a = new PipedInputStream(b);
        a.close();
        //-RAC@ check a.isOpen;
    }

    public static void wrong_connectLater(PipedInputStream a, PipedOutputStream b) throws IOException {
        //-RAC@ assume a.isOpen;
        a.connect(b);
        //-RAC@ check !a.isOpen;
    }

    public static void wrong_badSize() throws IOException {
        boolean thrown = false;
        try { new PipedInputStream(0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }
}
