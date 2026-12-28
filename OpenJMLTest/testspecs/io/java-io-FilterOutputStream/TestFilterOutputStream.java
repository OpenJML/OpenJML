import java.io.*;

public class TestFilterOutputStream {

    //-RAC@ requires out.isOpen;
    public static void open(FileOutputStream out) throws IOException {
        FilterOutputStream s = new FilterOutputStream(out);
        //-RAC@ check s.isOpen;
        s.write(1);
        s.flush();
        s.close();
        //-RAC@ check !s.isOpen & !out.isOpen;
    }

    //-RAC@ requires out.isOpen;
    public static void closed_write(FileOutputStream out) throws IOException {
        FilterOutputStream s = new FilterOutputStream(out);
        s.close();
        boolean thrown = false;
        try { s.write(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    //-RAC@ requires out.isOpen;
    public static void closed_writeArray(FileOutputStream out) throws IOException {
        FilterOutputStream s = new FilterOutputStream(out);
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    //-RAC@ requires out.isOpen;
    public static void closed_writeRange(FileOutputStream out) throws IOException {
        FilterOutputStream s = new FilterOutputStream(out);
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    //-RAC@ requires out.isOpen;
    public static void wrong_closed(FileOutputStream out) throws IOException {
        FilterOutputStream s = new FilterOutputStream(out);
        s.close();
        boolean thrown = false;
        try { s.write(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static int closedBytes() throws IOException {
        ByteArrayOutputStream out = new ByteArrayOutputStream();
        FilterOutputStream s = new FilterOutputStream(out);
        s.close();
        s.write(1);
        return out.size();
    }

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestFilterOutputStream", null);
        f.deleteOnExit();
        try (FileOutputStream w = new FileOutputStream(f)) { w.write(200); w.write(1); w.write(2); }
        open(new FileOutputStream(f));
        closed_write(new FileOutputStream(f));
        closed_writeArray(new FileOutputStream(f));
        closed_writeRange(new FileOutputStream(f));
        wrong_closed(new FileOutputStream(f));
        System.out.println(closedBytes());
        System.out.println("END");
    }
}
