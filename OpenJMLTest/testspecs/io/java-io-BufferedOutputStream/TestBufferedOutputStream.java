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
    public static void wrong_underlying(FileOutputStream out) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(out);
        s.close();
        boolean thrown = false;
        try { out.write(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_write(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(1); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_write_throws(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(1); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_write_works(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(1); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeArray(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeArray_throws(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeArray_works(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeRange(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 2); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeRange_throws(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeRange_works(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeEmptyArray(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(new byte[0]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyArray_throws(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(new byte[0]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeEmptyArray_works(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(new byte[0]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeEmptyRange(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyRange_throws(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeEmptyRange_works(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeBadRange(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 1, 2); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeBadRange_throws(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeBadRange_works(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_flush(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_flush_throws(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_flush_works(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_close(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close(File f) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(new FileOutputStream(f));
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestBufferedOutputStream", null);
        f.deleteOnExit();
        try (FileOutputStream w = new FileOutputStream(f)) { w.write(200); w.write(1); w.write(2); }
        open(new FileOutputStream(f));
        closesUnderlying(new FileOutputStream(f));
        badSize();
        wrong_underlying(new FileOutputStream(f));
        closed_write(f);
        wrong_closed_write_throws(f);
        wrong_closed_write_works(f);
        closed_writeArray(f);
        wrong_closed_writeArray_throws(f);
        wrong_closed_writeArray_works(f);
        closed_writeRange(f);
        wrong_closed_writeRange_throws(f);
        wrong_closed_writeRange_works(f);
        closed_writeEmptyArray(f);
        wrong_closed_writeEmptyArray_throws(f);
        wrong_closed_writeEmptyArray_works(f);
        closed_writeEmptyRange(f);
        wrong_closed_writeEmptyRange_throws(f);
        wrong_closed_writeEmptyRange_works(f);
        closed_writeBadRange(f);
        wrong_closed_writeBadRange_throws(f);
        wrong_closed_writeBadRange_works(f);
        closed_flush(f);
        wrong_closed_flush_throws(f);
        wrong_closed_flush_works(f);
        closed_close(f);
        wrong_closed_close(f);
        System.out.println("END");
    }
}
