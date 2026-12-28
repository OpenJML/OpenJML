import java.io.*;

public class TestBufferedOutputStream {

    //-RAC@ requires out.isOpen;
    public static void open(FileOutputStream out) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(out);
        //-RAC@ check s.isOpen;
        s.write(1);
        s.write(new byte[2], 0, 2);
        s.flush();
        s.close();
        //-RAC@ check !s.isOpen & !out.isOpen;
    }

    //-RAC@ requires out.isOpen;
    public static boolean closedWrite(FileOutputStream out) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(out);
        s.close();
        boolean thrown = false;
        try { s.write(1); } catch (IOException e) { thrown = true; }
        return thrown; // the specs allow either
    }

    //-RAC@ requires out.isOpen;
    public static boolean closedFlush(FileOutputStream out) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(out);
        s.close();
        boolean thrown = false;
        try { s.write(1); s.flush(); } catch (IOException e) { thrown = true; }
        return thrown; // the specs allow either
    }

    //-RAC@ requires out.isOpen;
    public static void closesUnderlying(FileOutputStream out) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(out);
        s.close();
        boolean thrown = false;
        try { out.write(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badSize() throws IOException {
        boolean thrown = false;
        try { new BufferedOutputStream(new ByteArrayOutputStream(), 0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    //-RAC@ requires out.isOpen;
    public static void wrong_closedThrows(FileOutputStream out) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(out);
        s.close();
        boolean thrown = false;
        try { s.write(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    //-RAC@ requires out.isOpen;
    public static void wrong_underlying(FileOutputStream out) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(out);
        s.close();
        boolean thrown = false;
        try { out.write(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestBufferedOutputStream", null);
        f.deleteOnExit();
        try (FileOutputStream w = new FileOutputStream(f)) { w.write(200); w.write(1); w.write(2); }
        open(new FileOutputStream(f));
        System.out.println("write throws " + closedWrite(new FileOutputStream(f)));
        System.out.println("flush throws " + closedFlush(new FileOutputStream(f)));
        closesUnderlying(new FileOutputStream(f));
        badSize();
        wrong_closedThrows(new FileOutputStream(f));
        wrong_underlying(new FileOutputStream(f));
        System.out.println("END");
    }
}
