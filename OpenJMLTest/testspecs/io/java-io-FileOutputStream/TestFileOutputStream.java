import java.io.*;

public class TestFileOutputStream {

    public static void append(File f, boolean append) throws IOException {
        FileOutputStream out = new FileOutputStream(f, append);
        //-RAC@ check out.isOpen & !out.wasClosed;
        //-RAC@ check out.append_flag == append;
        out.write(1);
        out.close();
        //-RAC@ check !out.isOpen & out.wasClosed;
    }

    public static boolean notFound(File f) {
        try {
            new FileOutputStream(f);
            return false;
        } catch (FileNotFoundException e) {
            return true;
        }
    }

    public static void wrong_open(String s) throws IOException {
        FileOutputStream out = new FileOutputStream(s);
        //-RAC@ check !out.isOpen;
        out.close();
    }

    public static void wrong_close(String s) throws IOException {
        FileOutputStream out = new FileOutputStream(s);
        out.close();
        //-RAC@ check !out.wasClosed;
    }

    public static void closed_write(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.write(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_write(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.write(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeArray(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeArray(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2]); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeRange(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeRange(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeEmptyArray(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.write(new byte[0]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyArray_throws(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.write(new byte[0]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeEmptyArray_works(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.write(new byte[0]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeEmptyRange(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyRange_throws(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeEmptyRange_works(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeBadRange(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeBadRange(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_flush(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_flush_throws(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_flush_works(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_close(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_getFD(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.getFD(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_getFD(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.getFD(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_getChannel(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.getChannel(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_getChannel(File f) throws IOException {
        FileOutputStream s = new FileOutputStream(f, true);
        s.close();
        boolean thrown = false;
        try { s.getChannel(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestFileOutputStream", null);
        f.deleteOnExit();
        append(f, false); append(f, true); wrong_open(f.getPath()); wrong_close(f.getPath());
        System.out.println("not found " + notFound(new File(f, "x"))); // f is not a directory
        System.out.println("length " + f.length());
        closed_write(f);
        wrong_closed_write(f);
        closed_writeArray(f);
        wrong_closed_writeArray(f);
        closed_writeRange(f);
        wrong_closed_writeRange(f);
        closed_writeEmptyArray(f);
        wrong_closed_writeEmptyArray_throws(f);
        wrong_closed_writeEmptyArray_works(f);
        closed_writeEmptyRange(f);
        wrong_closed_writeEmptyRange_throws(f);
        wrong_closed_writeEmptyRange_works(f);
        closed_writeBadRange(f);
        wrong_closed_writeBadRange(f);
        closed_flush(f);
        wrong_closed_flush_throws(f);
        wrong_closed_flush_works(f);
        closed_close(f);
        wrong_closed_close(f);
        closed_getFD(f);
        wrong_closed_getFD(f);
        closed_getChannel(f);
        wrong_closed_getChannel(f);
        openDescriptor(new FileDescriptor());
        openName(temp().getPath());
        nullName(true);
        System.out.println("END");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static File temp() throws IOException {
        File f = File.createTempFile("TestFileOutputStream", null);
        f.deleteOnExit();
        return f;
    }

    public static void openDescriptor(FileDescriptor d) throws IOException {
        FileOutputStream s = new FileOutputStream(d);
        FileDescriptor e = s.getFD();
        //@ check e == d;
        //-RAC@ check s.isOpen;
    }

    public static void openName(String n) throws IOException {
        FileOutputStream s = new FileOutputStream(n, true), t = new FileOutputStream(n, false);
        //-RAC@ check s.isOpen & t.isOpen;
        s.close();
        t.close();
        //-RAC@ check !s.isOpen & !t.isOpen;
    }

    public static void nullName(boolean b) throws IOException {
        /*@ nullable */ String n = null;
        boolean t = false;
        try { FileOutputStream s = new FileOutputStream(n, b); } catch (NullPointerException e) { t = true; }
        //@ check t;
    }
}
