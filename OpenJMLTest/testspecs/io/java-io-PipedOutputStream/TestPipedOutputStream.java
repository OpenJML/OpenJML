import java.io.*;

public class TestPipedOutputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        connect(new PipedInputStream());
        wrong_connect_1(new PipedInputStream());
        wrong_connect_2(new PipedInputStream());
        connectLater(new PipedOutputStream(), new PipedInputStream());
        wrong_connectLater(new PipedOutputStream(), new PipedInputStream());
        write(new PipedOutputStream(), new PipedInputStream());
        wrong_write(new PipedOutputStream(), new PipedInputStream());
        transfer(new PipedInputStream());
        System.out.println("DONE");
    }

    public static void connect(PipedInputStream b) throws IOException {
        PipedOutputStream a = new PipedOutputStream(b);
        //-RAC@ check a.isOpen;
        a.close();
        //-RAC@ check !a.isOpen;
    }

    public static void connectLater(PipedOutputStream a, PipedInputStream b) throws IOException {
        //-RAC@ assume a.isOpen;
        a.connect(b);
        //-RAC@ check a.isOpen;
    }

    public static void write(PipedOutputStream a, PipedInputStream b) throws IOException {
        //-RAC@ assume a.isOpen;
        a.connect(b);
        a.write(5);
        //-RAC@ check a.isOpen;
    }

    public static void wrong_connect_1(PipedInputStream b) throws IOException {
        PipedOutputStream a = new PipedOutputStream(b);
        //-RAC@ check !a.isOpen;
    }

    public static void wrong_connect_2(PipedInputStream b) throws IOException {
        PipedOutputStream a = new PipedOutputStream(b);
        a.close();
        //-RAC@ check a.isOpen;
    }

    public static void wrong_connectLater(PipedOutputStream a, PipedInputStream b) throws IOException {
        //-RAC@ assume a.isOpen;
        a.connect(b);
        //-RAC@ check !a.isOpen;
    }

    public static void wrong_write(PipedOutputStream a, PipedInputStream b) throws IOException {
        //-RAC@ assume a.isOpen;
        a.connect(b);
        a.write(5);
        //-RAC@ check !a.isOpen;
    }

    public static void transfer(PipedInputStream i) throws IOException {
        PipedOutputStream o = new PipedOutputStream(i);
        byte[] b = { 7, 8, 9 };
        o.write(b, 1, 2);
        o.flush();
        //@ check b[0] == 7 & b[1] == 8;
    }
}
