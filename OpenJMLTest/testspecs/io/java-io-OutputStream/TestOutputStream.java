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
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_write() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeArray() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeArray() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2]); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeRange() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeRange() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeEmptyArray() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[0]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyArray_throws() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[0]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeEmptyArray_works() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[0]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeEmptyRange() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyRange_throws() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeEmptyRange_works() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeBadRange() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeBadRange() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_flush() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_flush_throws() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_flush_works() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_close() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void main(String... args) throws IOException {
        open();
        closed_write();
        wrong_closed_write();
        closed_writeArray();
        wrong_closed_writeArray();
        closed_writeRange();
        wrong_closed_writeRange();
        closed_writeEmptyArray();
        wrong_closed_writeEmptyArray_throws();
        wrong_closed_writeEmptyArray_works();
        closed_writeEmptyRange();
        wrong_closed_writeEmptyRange_throws();
        wrong_closed_writeEmptyRange_works();
        closed_writeBadRange();
        wrong_closed_writeBadRange();
        closed_flush();
        wrong_closed_flush_throws();
        wrong_closed_flush_works();
        closed_close();
        wrong_closed_close();
        constructed();
        badRange(new ByteArrayOutputStream(), new byte[2], 1, 2);
        System.out.println("END");
    }

    static class Sink extends OutputStream {
        //-RAC@ public normal_behavior
        //-RAC@   ensures isOpen & outputBytes.length == 0;
        //@ pure
        public Sink() { super(); }
        @org.jmlspecs.annotation.SkipEsc
        public void write(int b) { }
    }

    public static void constructed() throws IOException {
        Sink s = new Sink();
        //-RAC@ check s.isOpen & s.outputBytes.length == 0;
    }

    public static void badRange(OutputStream s, byte[] b, int o, int n) throws IOException {
        if (o >= 0 && n >= 0 && n <= b.length - o) return;
        //-RAC@ assume s.isOpen;
        boolean t = false;
        try { s.write(b, o, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }
}
