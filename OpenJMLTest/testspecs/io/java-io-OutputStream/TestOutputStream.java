import java.io.*;

public class TestOutputStream {

    public static void open() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        //-RAC@ check s.isOpen & !s.wasClosed;
        s.flush();
        s.close();
        //-RAC@ check !s.isOpen & s.wasClosed;
        s.close();
    }

    public static void closed_write() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_writeArray() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_writeRange() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void main(String... args) throws IOException {
        open();
        closed_write();
        closed_writeArray();
        closed_writeRange();
        wrong_closed();
        System.out.println("END");
    }
}
