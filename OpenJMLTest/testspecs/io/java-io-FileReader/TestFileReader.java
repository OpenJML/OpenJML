import java.io.*;

public class TestFileReader {

    public static int open(File f) throws IOException {
        FileReader s = new FileReader(f);
        //-RAC@ check s.isOpen;
        int a = s.read();
        //@ check -1 <= a <= 65535;
        s.close();
        //-RAC@ check !s.isOpen;
        return a;
    }

    public static void wrong_open(File f) throws IOException {
        FileReader s = new FileReader(f);
        //-RAC@ check !s.isOpen;
    }

    public static void closed_read(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_read(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readArray(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(new char[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readArray(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(new char[2]); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readRange(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readRange(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readBuffer(File f, java.nio.CharBuffer cb) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(cb); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readBuffer(File f, java.nio.CharBuffer cb) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(cb); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skip(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.skip(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skip(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.skip(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_ready(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.ready(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_ready(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.ready(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_mark(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.mark(5); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_mark(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.mark(5); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_reset(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_reset(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_transferTo(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.transferTo(new StringWriter()); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_transferTo(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.transferTo(new StringWriter()); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readEmptyArray(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(new char[0]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readEmptyArray_throws(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(new char[0]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readEmptyArray_works(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(new char[0]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readEmptyRange(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readEmptyRange_throws(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readEmptyRange_works(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skip0(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.skip(0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skip0_throws(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.skip(0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_skip0_works(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.skip(0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skipNegative(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.skip(-1); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skipNegative_throws(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.skip(-1); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_skipNegative_works(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.skip(-1); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readBadRange(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readBadRange(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.read(new char[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_close(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_markNegative(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.mark(-1); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_markNegative(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        boolean thrown = false;
        try { s.mark(-1); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_markSupported(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        var r = s.markSupported();
        //@ check !r;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_markSupported(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        var r = s.markSupported();
        //@ check !(!r);
    }

    public static void closed_getEncoding(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        /*@ nullable */ String r = s.getEncoding();
        //@ check r == null;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_getEncoding(File f) throws IOException {
        FileReader s = new FileReader(f);
        s.close();
        /*@ nullable */ String r = s.getEncoding();
        //@ check !(r == null);
    }

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestFileReader", null);
        f.deleteOnExit();
        try (FileOutputStream w = new FileOutputStream(f)) { w.write(65); w.write(66); }
        System.out.println(open(f));
        wrong_open(f);
        closed_read(f);
        wrong_closed_read(f);
        closed_readArray(f);
        wrong_closed_readArray(f);
        closed_readRange(f);
        wrong_closed_readRange(f);
        closed_readBuffer(f, java.nio.CharBuffer.allocate(2));
        wrong_closed_readBuffer(f, java.nio.CharBuffer.allocate(2));
        closed_skip(f);
        wrong_closed_skip(f);
        closed_ready(f);
        wrong_closed_ready(f);
        closed_mark(f);
        wrong_closed_mark(f);
        closed_reset(f);
        wrong_closed_reset(f);
        closed_transferTo(f);
        wrong_closed_transferTo(f);
        closed_readEmptyArray(f);
        wrong_closed_readEmptyArray_throws(f);
        wrong_closed_readEmptyArray_works(f);
        closed_readEmptyRange(f);
        wrong_closed_readEmptyRange_throws(f);
        wrong_closed_readEmptyRange_works(f);
        closed_skip0(f);
        wrong_closed_skip0_throws(f);
        wrong_closed_skip0_works(f);
        closed_skipNegative(f);
        wrong_closed_skipNegative_throws(f);
        wrong_closed_skipNegative_works(f);
        closed_readBadRange(f);
        wrong_closed_readBadRange(f);
        closed_close(f);
        wrong_closed_close(f);
        closed_markNegative(f);
        wrong_closed_markNegative(f);
        closed_markSupported(f);
        wrong_closed_markSupported(f);
        closed_getEncoding(f);
        wrong_closed_getEncoding(f);
        openNames(temp().getPath(), java.nio.charset.StandardCharsets.UTF_8);
        openFile(temp(), java.nio.charset.StandardCharsets.UTF_8);
        openDescriptor(new FileDescriptor());
        System.out.println("END");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static File temp() throws IOException {
        File f = File.createTempFile("TestFileReader", null);
        f.deleteOnExit();
        return f;
    }

    public static void openNames(String n, java.nio.charset.Charset c) throws IOException {
        FileReader r = new FileReader(n), s = new FileReader(n, c);
        //-RAC@ check r.isOpen & s.isOpen;
        r.close();
        s.close();
        boolean t = false;
        try { int i = r.read(); } catch (IOException e) { t = true; }
        //@ check t;
    }

    public static void openFile(File f, java.nio.charset.Charset c) throws IOException {
        FileReader s = new FileReader(f, c);
        //-RAC@ check s.isOpen;
        boolean m = s.markSupported();
        //@ check !m;
        s.close();
        //-RAC@ check !s.isOpen;
    }

    public static void openDescriptor(FileDescriptor d) throws IOException {
        FileReader s = new FileReader(d);
        //-RAC@ check s.isOpen;
    }
}
