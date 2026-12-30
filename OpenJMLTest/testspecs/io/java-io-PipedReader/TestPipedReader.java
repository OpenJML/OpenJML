import java.io.*;

public class TestPipedReader {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        connect(new PipedWriter());
        wrong_connect_1(new PipedWriter());
        wrong_connect_2(new PipedWriter());
        connectLater(new PipedReader(), new PipedWriter());
        wrong_connectLater(new PipedReader(), new PipedWriter());
        badSize();
        wrong_badSize();
        System.out.println("DONE");
    }

    public static void connect(PipedWriter b) throws IOException {
        PipedReader a = new PipedReader(b);
        //-RAC@ check a.isOpen;
        a.close();
        //-RAC@ check !a.isOpen;
    }

    public static void connectLater(PipedReader a, PipedWriter b) throws IOException {
        //-RAC@ assume a.isOpen;
        a.connect(b);
        //-RAC@ check a.isOpen;
    }

    public static void badSize() throws IOException {
        boolean thrown = false;
        try { new PipedReader(0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_connect_1(PipedWriter b) throws IOException {
        PipedReader a = new PipedReader(b);
        //-RAC@ check !a.isOpen;
    }

    public static void wrong_connect_2(PipedWriter b) throws IOException {
        PipedReader a = new PipedReader(b);
        a.close();
        //-RAC@ check a.isOpen;
    }

    public static void wrong_connectLater(PipedReader a, PipedWriter b) throws IOException {
        //-RAC@ assume a.isOpen;
        a.connect(b);
        //-RAC@ check !a.isOpen;
    }

    public static void wrong_badSize() throws IOException {
        boolean thrown = false;
        try { new PipedReader(0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }
}
