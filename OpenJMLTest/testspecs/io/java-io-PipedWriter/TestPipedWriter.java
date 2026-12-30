import java.io.*;

public class TestPipedWriter {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        connect(new PipedReader());
        wrong_connect_1(new PipedReader());
        wrong_connect_2(new PipedReader());
        connectLater(new PipedWriter(), new PipedReader());
        wrong_connectLater(new PipedWriter(), new PipedReader());
        write(new PipedWriter(), new PipedReader());
        wrong_write(new PipedWriter(), new PipedReader());
        transfer(new PipedReader());
        System.out.println("DONE");
    }

    public static void connect(PipedReader b) throws IOException {
        PipedWriter a = new PipedWriter(b);
        //-RAC@ check a.isOpen;
        a.close();
        //-RAC@ check !a.isOpen;
    }

    public static void connectLater(PipedWriter a, PipedReader b) throws IOException {
        //-RAC@ assume a.isOpen;
        a.connect(b);
        //-RAC@ check a.isOpen;
    }

    public static void write(PipedWriter a, PipedReader b) throws IOException {
        //-RAC@ assume a.isOpen;
        a.connect(b);
        a.write(5);
        //-RAC@ check a.isOpen;
    }

    public static void wrong_connect_1(PipedReader b) throws IOException {
        PipedWriter a = new PipedWriter(b);
        //-RAC@ check !a.isOpen;
    }

    public static void wrong_connect_2(PipedReader b) throws IOException {
        PipedWriter a = new PipedWriter(b);
        a.close();
        //-RAC@ check a.isOpen;
    }

    public static void wrong_connectLater(PipedWriter a, PipedReader b) throws IOException {
        //-RAC@ assume a.isOpen;
        a.connect(b);
        //-RAC@ check !a.isOpen;
    }

    public static void wrong_write(PipedWriter a, PipedReader b) throws IOException {
        //-RAC@ assume a.isOpen;
        a.connect(b);
        a.write(5);
        //-RAC@ check !a.isOpen;
    }

    public static void transfer(PipedReader i) throws IOException {
        PipedWriter o = new PipedWriter(i);
        char[] b = { 'x', 'y', 'z' };
        o.write(b, 1, 2);
        o.flush();
        //@ check b[0] == 'x' & b[1] == 'y';
    }
}
